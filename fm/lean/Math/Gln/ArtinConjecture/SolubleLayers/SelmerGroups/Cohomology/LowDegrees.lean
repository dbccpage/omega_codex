import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cohomology.Exactness
noncomputable section
namespace ArtinSoluble.DiscreteCohomology
open Function
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {K K' H H' N N' : Subgroup G} {R : Type} [Ring R] {M₁ M M' : Type} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {k n : ℕ}
  {ρ₁ : Representation R K M₁} {ρ : Representation R K M} {ρ' : Representation R K M'}
  {σ : Representation R K' M'} {i : M₁ →ₗ[R] M} {q π : M →ₗ[R] M'}
  {P : Type} [MulAction G P] [HasInertia G P] {S S' Z Z' T : Set P} {ι : Type} [Finite ι] {v : ι → P}

theorem fin_one_fun_eq_vec (x : Fin 1 → G) : x = ![x 0] := by ext i; fin_cases i; rfl
theorem fin_two_fun_eq_vec (x : Fin 2 → G) : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
theorem fin_three_fun_eq_vec (x : Fin 3 → G) : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
theorem fin_four_fun_eq_vec (x : Fin 4 → G) : x = ![x 0, x 1, x 2, x 3] := by ext i; fin_cases i <;> rfl
theorem dF1 (f : Fn G M 1) (a b) : dF f ![a, b] = f ![b] - f ![a] := by simp only [dF_cons, dF_nil]
theorem dF2 (f : Fn G M 2) (a b c) : dF f ![a, b, c] = f ![b, c] - f ![a, c] + f ![a, b] := by
  simp only [dF_cons, dF_nil]; abel
theorem dF3 (f : Fn G M 3) (a b c e) :
    dF f ![a, b, c, e] = f ![b, c, e] - f ![a, c, e] + f ![a, b, e] - f ![a, b, c] := by
  simp only [dF_cons, dF_nil]; abel

theorem closed0 {f : Fn G M 1} (d : dF f = 0) (x) : f x = f ![1] := by
  rw [fin_one_fun_eq_vec x, ← sub_eq_zero, ← dF1, d]; rfl
theorem closed1 {f : Fn G M 2} (d : dF f = 0) (a b) : f ![a, b] = f ![1, b] - f ![1, a] := by
  have := dF2 f 1 a b
  rw [d, Pi.zero_apply] at this
  grind
theorem closed2 {f : Fn G M 3} (d : dF f = 0) : ∃ F : G → G → M, ∀ a b c, f ![a, b, c] = F b c - F a c + F a b :=
  ⟨fun a b => f ![1, a, b], fun a b c => by have := dF3 f 1 a b c; rw [d, Pi.zero_apply] at this; grind⟩

theorem IsCochain.equiv2 {f : Fn G M 2} (h : IsCochain ρ H N f) (g : K) (hg : (g : G) ∈ H) (a b) :
    ρ g (f ![a, b]) = f ![g * a, g * b] := (h.equiv g hg _).symm.trans (congrArg f (fin_two_fun_eq_vec _))
theorem IsCochain.equiv3 {f : Fn G M 3} (h : IsCochain ρ H N f) (g : K) (hg : (g : G) ∈ H) (a b c) :
    ρ g (f ![a, b, c]) = f ![g * a, g * b, g * c] := (h.equiv g hg _).symm.trans (congrArg f (fin_three_fun_eq_vec _))

theorem evalCohomologyZero_injective : Injective (evalCohomologyZero ρ H N) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  obtain ⟨f, d, rfl⟩ := Cx.cls_surj _ c
  exact (Cx.cls_eq_zero _).2 ((Cx.mem_B_zero _).2 (Subtype.ext (funext fun x => (closed0 congr(($d).1) x).trans hc)))

theorem range_evalCohomologyZero : LinearMap.range (evalCohomologyZero ρ H N) = Z0 ρ H := by
  ext m
  constructor
  · rintro ⟨c, rfl⟩ g hg
    obtain ⟨f, d, rfl⟩ := Cx.cls_surj _ c
    exact (f.2.equiv g hg _).symm.trans (closed0 congr(($d).1) _)
  · intro hm
    refine ⟨(cx ρ H N).cls ⟨fun _ => m, ⟨default, fun _ _ _ => rfl⟩, fun g hg _ => (hm g hg).symm, fun _ _ _ => rfl,
      by simp⟩ (Subtype.ext (funext fun x => ?_)), rfl⟩
    rw [fin_two_fun_eq_vec x]; exact (dF1 _ _ _).trans (sub_self m)

theorem IsCochain.inhomogeneousOneCochain_mem {f : Fn G M 2} (h : IsCochain ρ H N f) (d : dF f = 0) : inhomogeneousOneCochain K f ∈ Z1 ρ H := by
  refine ⟨h.smooth.imp fun U hU a u _ _ hu => hU _ _ fun i => ?_, fun a b ha _ => ?_⟩
  swap
  · fin_cases i
    · simp
    · exact U.isNormal'.conj_mem _ hu _
  · simp [inhomogeneousOneCochain, h.equiv2 a ha, closed1 d a]

theorem IsCochain.inhomogeneousOneCochain_eq_zero {f : Fn G M 2} (h : IsCochain ρ H N f) (d : dF f = 0) (a : K) (ha : (a : G) ∈ H ⊓ N) :
    inhomogeneousOneCochain K f a = 0 := by
  rw [inhomogeneousOneCochain, h.through ![1, 1] ![1, a] (by simpa [Fin.forall_fin_two] using ha), closed1 d, sub_self]

theorem IsCochain.one_mul {f : Fn G M 2} (h : IsCochain ρ H N f) (d : dF f = 0) (g : K) (hg : (g : G) ∈ H) (x) :
    f ![1, g * x] = inhomogeneousOneCochain K f g + ρ g (f ![1, x]) := by simp [inhomogeneousOneCochain, h.equiv2 g hg, closed1 d g]

theorem IsCochain.through_one {f : Fn G M 2} (h : IsCochain ρ H N' f) (d : dF f = 0) (t : TrivialOn ρ (H ⊓ N))
    (z : ∀ a : K, (a : G) ∈ H ⊓ N → inhomogeneousOneCochain K f a = 0) : Through (K ⊓ H ⊓ N) f := by
  intro x y e
  have : ∀ i, f ![1, y i] = f ![1, x i] := fun i => by
    have := h.one_mul d ⟨_, (e i).1.1⟩ (e i).1.2 (x i)
    rw [z _ ⟨(e i).1.2, (e i).2⟩, t _ ⟨(e i).1.2, (e i).2⟩] at this
    simpa using this
  rw [fin_two_fun_eq_vec x, fin_two_fun_eq_vec y, closed1 d (x 0), closed1 d (y 0), this, this]

theorem Through.of_d {b : Fn G M 1} (h : Through N (dF b)) : Through N b := fun x y e => by
  have := h ![1, x 0] ![1, y 0] (by simpa [Fin.forall_fin_two] using e 0)
  rwa [dF1, dF1, ← fin_one_fun_eq_vec, ← fin_one_fun_eq_vec, sub_left_inj] at this

theorem IsCochain.primitive {f : Fn G M 2} (h : IsCochain ρ H N f) (d : dF f = 0) {m : M}
    (hm : ∀ a : K, (a : G) ∈ H → inhomogeneousOneCochain K f a = ρ a m - m) : ∃ b : Fn G M 1, IsCochain ρ H N b ∧ dF b = f ∧ b ![1] = m := by
  have db : dF (fun x : Fin 1 → G => f ![1, x 0] + m) = f := funext fun x => by
    rw [fin_two_fun_eq_vec x, dF1, closed1 d (x 0)]; simp
  refine ⟨_, ⟨h.smooth.imp fun _ hU => .of_d (db.symm ▸ hU), fun g hg x => ?_, .of_d (db.symm ▸ h.through), by simp⟩,
    db, by simpa using closed1 d 1 1⟩
  simp only [h.one_mul d g hg, hm g hg, map_add]; abel

theorem mem_B_one_iff {c : (cx ρ H N).X 1} (d : (cx ρ H N).d 1 c = 0) : c ∈ (cx ρ H N).B 1 ↔ inhomogeneousOneCochain K c.1 ∈ B1 ρ H := by
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨b.1 ![1], fun a ha => (dF1 b.1 _ _).trans ?_⟩
    rw [← b.2.equiv a ha, fin_one_fun_eq_vec fun i => (a : G) * ![1] i]; simp
  · rintro ⟨m, hm⟩
    obtain ⟨b, hb, e, -⟩ := IsCochain.primitive c.2 congr(($d).1) hm
    exact ⟨⟨b, hb⟩, Subtype.ext e⟩

theorem exists_extension (U : OpenNormalSubgroup G) (Φ : (Fin (n + 1) → K) → Fn G M (n + 1))
    (c₁ : ∀ a b : Fin (n + 1) → K, (∀ i, (a i : G) ∈ H) → (∀ i, (b i : G) ∈ H) →
      (∀ i, ((b i : G) : G ⧸ U.toSubgroup) = (a i : G)) → Φ b = Φ a) (c₂ : ∀ a, Through U.toSubgroup (Φ a))
    (eq : ∀ g : K, (g : G) ∈ H → ∀ (a : Fin (n + 1) → K) (x : Fin (n + 1) → G), (∀ i, (a i : G) ∈ H) →
      Φ (fun i => g * a i) (fun i => g * x i) = ρ g (Φ a x)) :
    ∃ s : G → K, (∀ x, (s x : G) ∈ H) ∧ IsCochain ρ H ⊥ (fun x => Φ (fun i => s (x i)) x) ∧
      (∀ a : Fin (n + 1) → K, (∀ i, (a i : G) ∈ H) → Φ (fun i => s (a i)) = Φ a) ∧
      ∀ (a : Fin (n + 1) → K) (x : Fin (n + 1) → G), (∀ i, (a i : G) ∈ H) →
        Φ (fun i => s (a i * x i)) = Φ fun i => a i * s (x i) := by
  obtain ⟨s, sH, sU, sE, s1⟩ := exists_section K H U
  have key := fun (a : Fin (n + 1) → K) (x : Fin (n + 1) → G) (ha : ∀ i, (a i : G) ∈ H) =>
    c₁ (fun i => a i * s (x i)) (fun i => s (a i * x i)) (fun i => H.mul_mem (ha i) (sH _)) (fun _ => sH _)
      fun i => sE _ (ha i) _
  refine ⟨s, sH, ⟨⟨U, fun x y e => ?_⟩, fun g hg x => ?_, .of_le_bot _ inf_le_right, by simp⟩,
    fun a ha => c₁ _ _ ha (fun _ => sH _) fun i => s1 _ (ha i), key⟩
  · simp only [sU _ _ (e _), c₂ _ x y e]
  · rw [key (fun _ => g) x fun _ => hg, eq g hg _ _ fun _ => sH _]

theorem exists_homogeneous_cocycle_of_mem_Z1 {h : K → M} (hh : h ∈ Z1 ρ H) (t : TrivialOn ρ (H ⊓ N)) (z : ∀ a : K, (a : G) ∈ H ⊓ N → h a = 0) :
    ∃ c : (cx ρ H N).X 1, (cx ρ H N).d 1 c = 0 ∧ ∀ a : K, (a : G) ∈ H → inhomogeneousOneCochain K c.1 a = h a := by
  obtain ⟨U, hU⟩ := hh.1
  obtain ⟨s, -, co, ext, -⟩ := exists_extension (ρ := ρ) (H := H) (n := 1) U (fun a _ => h (a 1) - h (a 0))
    (fun a b ha hb e => by
      have : ∀ i, h (b i) = h (a i) := fun i => by
        simpa using hU (a i) ((a i)⁻¹ * b i) (ha i) (H.mul_mem (H.inv_mem (ha i)) (hb i)) (QuotientGroup.eq.1 (e i).symm)
      simp only [this]) (fun _ _ _ _ => rfl) fun g hg a _ ha => by simp [hh.2 g _ hg (ha _)]
  have d : dF (fun x : Fin 2 → G => h (s (x 1)) - h (s (x 0))) = 0 := funext fun x => by rw [fin_three_fun_eq_vec x, dF2]; simp
  have e : ∀ a : K, (a : G) ∈ H → inhomogeneousOneCochain K (fun x : Fin 2 → G => h (s (x 1)) - h (s (x 0))) a = h a := fun a ha => by
    simpa [inhomogeneousOneCochain, Z1.map_one hh] using congrFun (ext ![1, a] (by simpa [Fin.forall_fin_two] using ha)) 1
  exact ⟨⟨_, co.of_through (co.through_one d t fun a ha => (e a ha.1).trans (z a ha))⟩, Subtype.ext d, e⟩

theorem IsCochain.inhomogeneousTwoCochain_mem {f : Fn G M 3} (h : IsCochain ρ H N f) (d : dF f = 0) : inhomogeneousTwoCochain K f ∈ Z2 ρ H := by
  refine ⟨h.smooth.imp fun U hU a b u v _ _ _ _ hu hv => hU _ _ fun i => mk_eq_mk.1 ?_, fun a b c ha _ _ => ?_⟩
  swap
  · have hu := (QuotientGroup.eq_one_iff (N := U.toSubgroup) _).2 hu
    have hv := (QuotientGroup.eq_one_iff (N := U.toSubgroup) _).2 hv
    fin_cases i <;> simp [hu, hv]
  · obtain ⟨F, hF⟩ := closed2 d
    simp only [inhomogeneousTwoCochain, h.equiv3 a ha]
    simp only [hF, mul_one, Subgroup.coe_mul, mul_assoc]; abel

theorem SmoothOn₂.congr {h : K → K → M} (hh : SmoothOn₂ H h) (hρ : Smooth ρ) (W : OpenNormalSubgroup G) :
    ∃ U : OpenNormalSubgroup G, U.toSubgroup ≤ W.toSubgroup ∧ ∀ {J : Type} (a b : J → K), (∀ i, (a i : G) ∈ H) →
      (∀ i, (b i : G) ∈ H) → (∀ i, ((b i : G) : G ⧸ U.toSubgroup) = (a i : G)) → ∀ i j l,
      ρ (b i) (h ((b i)⁻¹ * b j) ((b j)⁻¹ * b l)) = ρ (a i) (h ((a i)⁻¹ * a j) ((a j)⁻¹ * a l)) := by
  obtain ⟨U, hU⟩ := hh
  have mem : ∀ {a b : K}, (a : G) ∈ H → (b : G) ∈ H → ((a⁻¹ * b : K) : G) ∈ H := fun ha hb => H.mul_mem (H.inv_mem ha) hb
  have c : ∀ {a b a' b' : K}, (a : G) ∈ H → (b : G) ∈ H → (a' : G) ∈ H → (b' : G) ∈ H →
      ((a' : G) : G ⧸ U.toSubgroup) = (a : G) → ((b' : G) : G ⧸ U.toSubgroup) = (b : G) → h a' b' = h a b :=
    fun ha hb ha' hb' e e' => by
      simpa using hU _ _ _ _ ha hb (mem ha ha') (mem hb hb') (QuotientGroup.eq.1 e.symm) (QuotientGroup.eq.1 e'.symm)
  obtain ⟨s, sH, sU, -, s1⟩ := exists_section K H U
  obtain ⟨V, hV⟩ := hρ.finite (Through.finite_range (U := U) (f := fun x : Fin 2 → G => h (s (x 0)) (s (x 1)))
    fun x y e => by simp only [sU _ _ (e _)])
  refine ⟨U ⊓ V ⊓ W, inf_le_right, fun a b ha hb e i j l => ?_⟩
  have e := fun i => (QuotientGroup.eq.1 (e i).symm).1
  have e' : ∀ i, ((b i : G) : G ⧸ U.toSubgroup) = (a i : G) := fun i => (QuotientGroup.eq.2 (e i).1).symm
  have m₁ := mem (ha i) (ha j); have m₂ := mem (ha j) (ha l)
  rw [c m₁ m₂ (mem (hb i) (hb j)) (mem (hb j) (hb l)) (by simp [e']) (by simp [e'])]
  simpa using congrArg (ρ (a i)) (hV ((a i)⁻¹ * b i) (e i).2 (h ((a i)⁻¹ * a j) ((a j)⁻¹ * a l))
    ⟨![((a i)⁻¹ * a j : K), ((a j)⁻¹ * a l : K)], c m₁ m₂ (sH _) (sH _) (s1 _ m₁) (s1 _ m₂)⟩)

theorem exists_of_Z2 {h : K → K → M} (hh : h ∈ Z2 ρ H) (hρ : Smooth ρ) : ∃ c : (cx ρ H ⊥).X 2,
    (cx ρ H ⊥).d 2 c = 0 ∧ (∀ a b : K, (a : G) ∈ H → (b : G) ∈ H → inhomogeneousTwoCochain K c.1 a b = h a b) ∧
    ∀ N, TrivialOn ρ (H ⊓ N) → (∀ g ∈ K ⊓ H, ∀ ν ∈ N, g⁻¹ * ν * g ∈ N) → (∀ a b ν : K, (a : G) ∈ H → (b : G) ∈ H →
      (ν : G) ∈ H ⊓ N → h (a * ν) b = h a b ∧ h a (b * ν) = h a b) → Through (K ⊓ H ⊓ N) c.1 := by
  obtain ⟨U, -, hU⟩ := hh.1.congr hρ default
  obtain ⟨s, sH, co, ext, mul⟩ := exists_extension (ρ := ρ) (H := H) (n := 2) U
    (fun a _ => ρ (a 0) (h ((a 0)⁻¹ * a 1) ((a 1)⁻¹ * a 2)))
    (fun a b ha hb e => by simp only [hU a b ha hb e]) (fun _ _ _ _ => rfl) fun g hg a _ ha => by simp [mul_assoc]
  have mem : ∀ x y, (((s x)⁻¹ * s y : K) : G) ∈ H := fun x y => H.mul_mem (H.inv_mem (sH x)) (sH y)
  refine ⟨⟨_, co⟩, Subtype.ext (funext fun x => ?_), fun a b ha hb => ?_, fun N t nor inv x y e => ?_⟩
  · rw [fin_four_fun_eq_vec x]
    refine (dF3 _ _ _ _ _).trans ?_
    have := congrArg (ρ (s (x 0))) (hh.2 _ _ _ (mem (x 0) (x 1)) (mem (x 1) (x 2)) (mem (x 2) (x 3)))
    simp [mul_assoc] at this ⊢
    grind
  · simpa [inhomogeneousTwoCochain] using congrFun (ext ![1, a, a * b] fun i => by
      fin_cases i; exacts [H.one_mem, ha, H.mul_mem ha hb]) 1
  · obtain ⟨ν, hν, rfl⟩ : ∃ ν : Fin 3 → K, (∀ i, (ν i : G) ∈ H ⊓ N) ∧ y = fun i => ν i * x i :=
      ⟨fun i => ⟨_, (e i).1.1⟩, fun i => ⟨(e i).1.2, (e i).2⟩, by simp⟩
    have : ∀ i j, ∃ μ : K, (μ : G) ∈ H ⊓ N ∧ (ν i * s (x i))⁻¹ * (ν j * s (x j)) = (s (x i))⁻¹ * s (x j) * μ := by
      intro i j
      have m := (H ⊓ N).mul_mem ((H ⊓ N).inv_mem (hν i)) (hν j)
      exact ⟨(s (x j))⁻¹ * ((ν i)⁻¹ * ν j) * s (x j),
        ⟨H.mul_mem (H.mul_mem (H.inv_mem (sH _)) m.1) (sH _), nor _ ⟨(s _).2, sH _⟩ _ m.2⟩, by group⟩
    choose μ hμ eμ using this
    refine (congrFun (mul ν x fun i => (hν i).1) 1).trans ?_
    rw [eμ, eμ, (inv _ _ _ (mem _ _) (show (((s (x 1))⁻¹ * s (x 2) * μ 1 2 : K) : G) ∈ H from
      H.mul_mem (mem _ _) (hμ _ _).1) (hμ _ _)).1, (inv _ _ _ (mem _ _) (mem _ _) (hμ _ _)).2, map_mul]
    exact t _ (hν 0) _

theorem mem_B_two_iff (hρ : Smooth ρ) {c : (cx ρ H ⊥).X 2} (d : (cx ρ H ⊥).d 2 c = 0) :
    c ∈ (cx ρ H ⊥).B 2 ↔ inhomogeneousTwoCochain K c.1 ∈ B2 ρ H := by
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨inhomogeneousOneCochain K b.1, b.2.smooth.imp fun U hU a u _ _ hu => hU _ _ fun i => ?_,
      fun a a' ha _ => (dF2 b.1 _ _ _).trans (by simp [inhomogeneousOneCochain, IsCochain.equiv2 b.2 a ha])⟩
    fin_cases i
    · simp
    · exact U.isNormal'.conj_mem _ hu _
  rintro ⟨u, su, hu⟩
  obtain ⟨F, hF⟩ := closed2 (f := c.1) congr(($d).1)
  obtain ⟨f, hf : IsCochain ρ H ⊥ f⟩ := c
  obtain ⟨W, hW⟩ := hf.smooth
  obtain ⟨U, le, hU⟩ := SmoothOn₂.congr (H := H) (h := fun a _ => u a)
    (su.imp fun _ h a _ x _ ha _ hx _ m _ => h a x ha hx m) hρ W
  obtain ⟨f', hf'⟩ : ∃ f' : G ⧸ U.toSubgroup → G ⧸ U.toSubgroup → G ⧸ U.toSubgroup → M,
      ∀ a b c : G, f ![a, b, c] = f' a b c :=
    ⟨fun a b c => f ![a.out, b.out, c.out], fun a b c => hW _ _ fun i => le (mk_eq_mk.1 (by fin_cases i <;> simp))⟩
  obtain ⟨s, sH, co, -⟩ := exists_extension (ρ := ρ) (H := H) (n := 1) U
    (fun a x => f ![a 0, x 0, x 1] - f ![a 0, a 1, x 1] + ρ (a 0) (u ((a 0)⁻¹ * a 1)))
    (fun a b ha hb e => by simp only [hU a b ha hb e 0 1 0, hf', e])
    (fun _ x y e => by simp only [hf', mk_eq_mk.2 (e _)]) fun g hg a _ ha => by simp [mul_assoc, hf.equiv3 g hg]
  have mem : ∀ x y, (((s x)⁻¹ * s y : K) : G) ∈ H := fun x y => H.mul_mem (H.inv_mem (sH x)) (sH y)
  refine ⟨⟨_, co⟩, Subtype.ext (funext fun x => ?_)⟩
  rw [fin_three_fun_eq_vec x]
  refine (dF2 _ _ _ _).trans ?_
  have := congrArg (ρ (s (x 0))) (hu _ _ (mem (x 0) (x 1)) (mem (x 1) (x 2)))
  simp [mul_assoc, inhomogeneousTwoCochain, hf.equiv3 _ (sH _)] at this hF ⊢
  simp only [hF] at this ⊢
  linear_combination (norm := abel) -this

end ArtinSoluble.DiscreteCohomology
