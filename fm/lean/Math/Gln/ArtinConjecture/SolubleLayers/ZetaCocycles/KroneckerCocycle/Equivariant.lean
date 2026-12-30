import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
namespace ArtinSoluble.Z.K
variable {R Γ B B' : Type*} [CommSemiring R] [Group Γ] [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B']
  {ρ : Representation R Γ B} {ρ' : Representation R Γ B'}

theorem exists_linear_choice {P : Type*} [AddCommGroup P] [Module R P] [Module.Projective R P] (Q : P → B → Prop)
    (add : ∀ a b a' b', Q a b → Q a' b' → Q (a + a') (b + b')) (smul : ∀ (r : R) a b, Q a b → Q (r • a) (r • b))
    (h : ∀ a, ∃ b, Q a b) : ∃ f : P →ₗ[R] B, ∀ a, Q a (f a) := by
  let S : Submodule R (P × B) :=
    ⟨⟨⟨{x | Q x.1 x.2}, add _ _ _ _⟩, by simpa using smul 0 _ _ (h 0).choose_spec⟩, fun r _ => smul r _ _⟩
  obtain ⟨g, hg⟩ := Module.projective_lifting_property (LinearMap.fst R P B ∘ₗ S.subtype) .id
    fun a => ⟨⟨(a, _), (h a).choose_spec⟩, rfl⟩
  refine ⟨LinearMap.snd R P B ∘ₗ S.subtype ∘ₗ g, fun a => ?_⟩
  have e : (g a).1.1 = a := LinearMap.congr_fun hg a
  have : Q (g a).1.1 _ := (g a).2
  rwa [e] at this

variable (ρ) in
def Equivariant {I : Type*} [MulAction Γ I] (c : List I → B) : Prop := ∀ (γ : Γ) s, c (s.map (γ • ·)) = ρ γ (c s)

theorem Equivariant.cob {I : Type*} [MulAction Γ I] {c : List I → B} (h : Equivariant ρ c) : Equivariant ρ (cob c) :=
  fun γ s => by simp only [cob_map, map_cob, h γ]

variable (ρ) in
structure Acyclic (S : AddSubgroup B) : Prop where
  smul : ∀ γ, ∀ b ∈ S, ρ γ b ∈ S
  exact : ∀ z : List Γ → B, Equivariant ρ z → (∀ s, z s ∈ S) → (∀ s, cob z s = 0) →
    ∃ w : List Γ → B, Equivariant ρ w ∧ (∀ s, w s ∈ S) ∧ ∀ s, cob w s = z s

theorem Acyclic.of_mean {S : AddSubgroup B} (hS : ∀ γ, ∀ b ∈ S, ρ γ b ∈ S) (m : (Γ → B) →+ B)
    (mem : ∀ f, (∀ g, f g ∈ S) → m f ∈ S) (const : ∀ b ∈ S, m (fun _ => b) = b)
    (smul : ∀ γ f, m (fun g => ρ γ (f (γ⁻¹ * g))) = ρ γ (m f)) : Acyclic ρ S :=
  ⟨hS, fun z h1 h2 h3 => ⟨fun s => m fun g => z (g :: s), fun γ s => by
    rw [← smul]; simp [← h1 γ], fun s => mem _ fun _ => h2 _, fun s => by
    rw [← map_cob m, ← const _ (h2 s)]; congr 1; ext g
    rw [cob_apply]; exact (sub_eq_zero.1 (h3 (g :: s))).symm⟩⟩

theorem Acyclic.image {S : AddSubgroup B} {N : AddSubgroup B'} (D : B →+ B') (hD : ∀ γ b, D (ρ γ b) = ρ' γ (D b))
    (hS : Acyclic ρ S) (hN : Acyclic ρ' N) (hZ : Acyclic ρ (S ⊓ N.comap D)) : Acyclic ρ' (S.map D ⊔ N) := by
  have mem (b) : b ∈ S.map D ⊔ N ↔ ∃ a ∈ S, b - D a ∈ N := by
    simp [AddSubgroup.mem_sup, ← eq_sub_iff_add_eq']
  refine ⟨fun γ b hb => ?_, fun z h1 h2 h3 => ?_⟩
  · obtain ⟨a, ha, e⟩ := (mem _).1 hb
    exact (mem _).2 ⟨_, hS.smul γ a ha, by simpa [hD] using hN.smul γ _ e⟩
  obtain ⟨y, y1, y2⟩ : ∃ y : List Γ → B, Equivariant ρ y ∧ ∀ s, y s ∈ S ∧ z s - D (y s) ∈ N := by
    choose y y1 y2 using fun s => (mem _).1 (h2 s)
    refine ⟨fun s => s.casesOn 0 fun g t => ρ g (y ((g :: t).map (g⁻¹ • ·))), ?_, ?_⟩
    · rintro γ (_ | ⟨g, t⟩) <;> simp [Function.comp_def, mul_assoc]
    · rintro (_ | ⟨g, t⟩)
      · simp [show z [] = 0 by simpa [cob_cons] using h3 [1]]
      · have := hN.smul g _ (y2 ((g :: t).map (g⁻¹ • ·)))
        rw [h1] at this
        exact ⟨hS.smul _ _ (y1 _), by simpa [hD] using this⟩
  obtain ⟨u, u1, u2, u3⟩ := hZ.exact (cob y) y1.cob (fun s => AddSubgroup.mem_inf.2 ⟨cob_mem fun t _ _ => (y2 t).1, by
    simpa [cob_sub, h3, map_cob] using cob_mem (s := s) fun t _ _ => (y2 t).2⟩) fun _ => cob_cob
  obtain ⟨w, w1, w2, w3⟩ := hS.exact (fun s => y s - u s) (fun γ s => by simp only [y1 γ, u1 γ, map_sub])
    (fun s => sub_mem (y2 s).1 (u2 s).1) fun s => by simp [cob_sub, u3]
  obtain ⟨v, v1, v2, v3⟩ := hN.exact (fun s => z s - D (y s) + D (u s))
    (fun γ s => by simp only [y1 γ, u1 γ, h1 γ, hD, map_sub, map_add]) (fun s => add_mem (y2 s).2 (u2 s).2)
    fun s => by simp [cob_sub, cob_add, ← map_cob, u3, h3]
  exact ⟨fun s => D (w s) + v s, fun γ s => by simp only [w1 γ, v1 γ, hD, map_add],
    fun s => (mem _).2 ⟨_, w2 s, by simpa using v2 s⟩, fun s => by rw [cob_add, ← map_cob, w3, v3, map_sub]; abel⟩

theorem Acyclic.exists_invariant {S : AddSubgroup B} (h : Acyclic ρ S) {c : B} (hc : ∀ γ, ρ γ c - c ∈ S) :
    ∃ c', c - c' ∈ S ∧ ∀ γ, ρ γ c' = c' := by
  let y : List Γ → B := fun s => s.casesOn 0 fun g t => t.casesOn (ρ g c) fun _ _ => 0
  have y1 : Equivariant ρ y := by rintro γ (_ | ⟨g, _ | _⟩) <;> simp [y]
  obtain ⟨w, w1, w2, w3⟩ := h.exact (cob y) y1.cob (by
    rintro (_ | ⟨g, _ | ⟨g', _ | _⟩⟩) <;> simp [y, cob_cons]
    simpa using sub_mem (hc g') (hc g)) fun _ => cob_cob
  refine ⟨c - w [1], by simpa using w2 _, fun γ => ?_⟩
  have : w [γ] - w [1] = ρ γ c - c := by simpa [cob_cons, y] using w3 [1, γ]
  rw [map_sub, ← w1, sub_eq_sub_iff_sub_eq_sub]; simpa using this.symm

variable {I : Type*} [MulAction Γ I]

theorem exists_frame (free : ∀ (γ : Γ) (i : I), γ • i = i → γ = 1) : ∃ g : I → Γ, ∀ γ i, g (γ • i) = γ * g i := by
  choose g hg using fun i : I => MulAction.mem_orbit_iff.1 ((MulAction.orbitRel Γ I).symm (Quotient.mk_out i))
  refine ⟨g, fun γ i => (inv_mul_eq_one.1 (free _ (Quotient.mk (MulAction.orbitRel Γ I) i).out ?_))⟩
  have e : Quotient.mk (MulAction.orbitRel Γ I) (γ • i) = .mk _ i := Quotient.sound ⟨γ, rfl⟩
  rw [mul_smul, mul_smul, hg, inv_smul_eq_iff, ← e, hg]

variable (ρ I) in
def cochainRep : Representation R Γ (List I → B) where
  toFun γ := LinearMap.pi fun s => ρ γ ∘ₗ LinearMap.proj (s.map (γ⁻¹ • ·))
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [Function.comp_def, mul_smul]

theorem cochainRep_apply (γ : Γ) (c : List I → B) : cochainRep ρ I γ c = fun s => ρ γ (c (s.map (γ⁻¹ • ·))) := rfl

theorem cochainRep_cob (γ : Γ) (c : List I → B) : cob (cochainRep ρ I γ c) = cochainRep ρ I γ (cob c) := by
  simp only [cochainRep_apply, cob_map, map_cob]

theorem equivariant_iff {c : List I → B} : Equivariant ρ c ↔ ∀ γ, cochainRep ρ I γ c = c :=
  ⟨fun h γ => by simp [cochainRep_apply, h γ⁻¹], fun h γ s => by
    simpa [cochainRep_apply, Function.comp_def] using (congrFun (h γ) (s.map (γ • ·))).symm⟩

theorem acyclic_pi (free : ∀ (γ : Γ) (i : I), γ • i = i → γ = 1) {S : List I → AddSubgroup B} (nil : ∀ b ∈ S [], b = 0)
    (hS : ∀ γ s, ∀ b ∈ S s, ρ γ b ∈ S (s.map (γ • ·))) : Acyclic (cochainRep ρ I) (.pi .univ S) := by
  obtain ⟨g, hg⟩ := exists_frame free
  refine .of_mean (fun γ c hc s _ => ?_)
    (.mk' (fun f s => s.casesOn 0 fun i t => f (g i) (i :: t)) fun _ _ => by ext (_ | _) <;> simp) ?_ ?_ ?_
  · simpa [cochainRep_apply, Function.comp_def] using hS γ _ _ (hc (s.map (γ⁻¹ • ·)) trivial)
  · rintro f hf (_ | _) _; exacts [(S _).zero_mem, hf _ _ trivial]
  · intro c hc; ext (_ | _); exacts [(nil _ (hc _ trivial)).symm, rfl]
  · intro γ f; ext (_ | _) <;> simp [cochainRep_apply, hg]

variable (ρ) in
structure IsPresheaf (S : List I → AddSubgroup B) : Prop where
  nil : ∀ b ∈ S [], b = 0
  mono : ∀ ⦃s t⦄, s ⊆ t → S s ≤ S t
  smul : ∀ γ s, ∀ b ∈ S s, ρ γ b ∈ S (s.map (γ • ·))

def cochains (S : List I → AddSubgroup B) (r : ℕ) : AddSubgroup (List I → B) :=
  .pi .univ fun s => (⨅ _ : s.length = r, S s) ⊓ ⨅ _ : s = [], ⊥

variable {S N : List I → AddSubgroup B} {d : ℕ} {c : List I → B}

theorem mem_cochains : c ∈ cochains S d ↔ (∀ s, s.length = d → c s ∈ S s) ∧ c [] = 0 := by
  simp [cochains, AddSubgroup.mem_pi, AddSubgroup.mem_iInf, forall_and]

def IsCob (S N : List I → AddSubgroup B) (d : ℕ) (c : List I → B) : Prop :=
  ∃ e : List I → B, (∀ s, s.length + 1 = d → e s ∈ S s) ∧ ∀ s, s.length = d → c s - cob e s ∈ N s

theorem IsPresheaf.exists_cochain (hS : IsPresheaf ρ S) (h : ∀ s, s.length = d → c s ∈ S s) :
    ∃ c' ∈ cochains S d, ∀ s, s.length = d → c' s = c s :=
  ⟨fun s => if s.length = d then c s else 0, mem_cochains.2 ⟨by simpa +contextual using h,
    ite_eq_right_iff.2 fun e => hS.nil _ (h _ e)⟩, by simp +contextual⟩

theorem IsPresheaf.mem_bd (hS : IsPresheaf ρ S) :
    c ∈ (cochains S d).map cobHom ⊔ cochains N (d + 1) ↔ IsCob S N (d + 1) c ∧ c [] = 0 := by
  rw [AddSubgroup.mem_sup]; constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, z, hz, rfl⟩
    rw [mem_cochains] at hz
    exact ⟨⟨e, fun s l => (mem_cochains.1 he).1 s (by omega), by simpa using hz.1⟩, by simpa using hz.2⟩
  · rintro ⟨⟨e, e1, e2⟩, h⟩
    obtain ⟨e', m, eq⟩ := hS.exists_cochain (d := d) fun s l => e1 s (by omega)
    refine ⟨_, ⟨e', m, rfl⟩, c - cob e', mem_cochains.2 ⟨fun s l => ?_, by simpa⟩, by simp⟩
    rw [Pi.sub_apply, cob_congr fun t _ _ => eq t (by omega)]; exact e2 s l

variable (free : ∀ (γ : Γ) (i : I), γ • i = i → γ = 1) (hS : IsPresheaf ρ S)
include free hS

theorem IsPresheaf.acyclic (r : ℕ) : Acyclic (cochainRep ρ I) (cochains S r) :=
  acyclic_pi free (by simp) fun γ s b hb => by
    simp only [AddSubgroup.mem_inf, AddSubgroup.mem_iInf, AddSubgroup.mem_bot, List.length_map, List.map_eq_nil_iff] at hb ⊢
    exact ⟨fun e => hS.smul _ _ _ (hb.1 e), fun e => by simp [hb.2 e]⟩

variable (hN : IsPresheaf ρ N) (le : ∀ s, N s ≤ S s)
include hN le

theorem acyclic_cycles (ex : ∀ r < d + 1, ExactAt (fun s => (S s : Set B)) (fun s => N s) r) :
    Acyclic (cochainRep ρ I) (cochains S d ⊓ (cochains N (d + 1)).comap cobHom) := by
  have up {S : List I → AddSubgroup B} (h : IsPresheaf ρ S) {r c} (hc : c ∈ cochains S r) : cob c ∈ cochains S (r + 1) :=
    mem_cochains.2 ⟨fun s l => cob_mem fun t ht _ => h.mono ht ((mem_cochains.1 hc).1 t (by omega)), rfl⟩
  have le' (r) : cochains N r ≤ cochains S r ⊓ (cochains N (r + 1)).comap cobHom := fun c hc =>
    ⟨mem_cochains.2 ((mem_cochains.1 hc).imp_left fun h s l => le _ (h s l)), up hN hc⟩
  induction d with
  | zero =>
    convert hN.acyclic free 0
    exact le_antisymm (fun c hc => mem_cochains.2 (by simp [(mem_cochains.1 hc.1).2])) (le' _)
  | succ d ih =>
    convert (hS.acyclic free d).image cobHom cochainRep_cob (hN.acyclic free _) (ih fun r _ => ex r (by omega))
    refine le_antisymm (fun c hc => hS.mem_bd.2 ?_) (sup_le ?_ (le' _))
    · exact ⟨ex _ (by omega) c (mem_cochains.1 hc.1).1 (mem_cochains.1 hc.2).1, (mem_cochains.1 hc.1).2⟩
    · rintro _ ⟨e, he, rfl⟩; exact ⟨up hS he, mem_cochains.2 (by simp)⟩

variable (hd : d ≠ 0) (ex : ∀ r < d, ExactAt (fun s => (S s : Set B)) (fun s => N s) r)
include hd ex

theorem exists_equivariant (h : ∀ γ, IsCob S N d (cochainRep ρ I γ c - c)) : ∃ c', Equivariant ρ c' ∧ IsCob S N d (c - c') := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hd
  have hB := Acyclic.image (ρ' := cochainRep ρ I) cobHom (fun γ c => cochainRep_cob γ c) (hS.acyclic free d)
    (hN.acyclic free (d + 1)) (acyclic_cycles (d := d) free hS hN le ex)
  obtain ⟨c', h1, h2⟩ := hB.exists_invariant (c := fun s => if s.length = d + 1 then c s else 0) fun γ =>
    hS.mem_bd.2 (by simpa +contextual [IsCob, cochainRep_apply] using h γ)
  exact ⟨c', equivariant_iff.2 h2, by simpa +contextual [IsCob] using (hS.mem_bd.1 h1).1⟩

theorem IsCob.exists_equivariant (h : IsCob S N d c) (hc : ∀ γ s, s.length = d → cochainRep ρ I γ c s - c s ∈ N s) :
    ∃ e : List I → B, Equivariant ρ e ∧ e [] = 0 ∧ (∀ s, s.length + 1 = d → e s ∈ S s) ∧
      ∀ s, s.length = d → c s - cob e s ∈ N s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hd
  obtain ⟨e, m, e2⟩ : ∃ e ∈ cochains S d, ∀ s, s.length = d + 1 → c s - cob e s ∈ N s := by
    obtain ⟨e, e1, e2⟩ := h
    obtain ⟨e', m, eq⟩ := hS.exists_cochain (d := d) fun s l => e1 s (by omega)
    exact ⟨e', m, fun s l => by rw [cob_congr fun t _ _ => eq t (by omega)]; exact e2 s l⟩
  obtain ⟨e', h1, h2⟩ := (acyclic_cycles free hS hN le ex).exists_invariant (c := e) fun γ =>
    AddSubgroup.mem_inf.2 ⟨sub_mem ((hS.acyclic free d).smul _ _ m) m, mem_cochains.2 ⟨fun s l => by
      have := hN.smul γ _ _ (e2 (s.map (γ⁻¹ • ·)) (by simpa))
      simp only [List.map_map, Function.comp_def, smul_inv_smul, List.map_id'] at this
      convert sub_mem (add_mem (hc γ s l) (e2 s l)) this using 1
      rw [map_sub, cobHom_apply, cochainRep_cob]; simp [cochainRep_apply], rfl⟩⟩
  rw [AddSubgroup.mem_inf, AddSubgroup.mem_comap, map_sub] at h1
  have m' := mem_cochains.1 (sub_sub_cancel e e' ▸ sub_mem m h1.1)
  exact ⟨e', equivariant_iff.2 h2, m'.2, fun s l => m'.1 s (by omega), fun s l => by
    simpa using add_mem (e2 s l) ((mem_cochains.1 h1.2).1 s l)⟩

end ArtinSoluble.Z.K
