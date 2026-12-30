import Gln.ArtinConjecture.AllFields.Chains.Orbits
noncomputable section
open scoped Classical TensorProduct DirectSum
open Function
namespace ArtinAllFields.Ch
variable {R Γ Γ' Δ I J A B C M N P : Type} [CommRing R] [Group Γ] [Group Γ'] [Group Δ] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
open ArtinSoluble.Z.K hiding ExactAt cob
attribute [-simp] Subgroup.coe_subtype
namespace Sys
variable {Φ : Sys R Γ I A} {Ψ : Sys R Γ' J B} {π π' : I → J} {g : ℕ} {c c' : List I → A → B}

theorem IsCocycle.rigid {σ : Representation R Γ B} {S : Submodule R B} (st : ∀ γ, ∀ b ∈ S, σ γ b ∈ S)
    (h : Φ.IsCocycle ⟨Φ.act, fun γ => σ γ, fun _ => S, ⊥⟩ id id (g + 1) c) (v : Φ.Valid) (pr : ∀ s, s ≠ [] → Module.Projective R (Φ.Stalk s))
    (Δ : Subgroup Γ) [Δ.Normal] (tr : ∀ γ ∈ Δ, ∀ b ∈ S, σ γ b = b) (ex : ∀ n ≤ g, ExactAt (Φ.res Δ.subtype).Ch (n : ℕ))
    (z : ∀ x, d x = 0 → (Φ.res Δ.subtype).desc (fun t a => if t.length = g + 2 then c t a else 0) x = 0) :
    ∃ b, Φ.IsCap ⟨Φ.act, fun γ => σ γ, fun _ => S, ⊥⟩ id id g b ∧ ∀ t, t.length = g + 2 → ∀ a ∈ Φ.sub t, c t a = cob (b · a) t := by
  have w := v.res Δ.subtype Δ.subtype_injective
  obtain ⟨τ, hτ⟩ := v.exists_deck Δ.subtype (QuotientGroup.mk' Δ) Δ.subtype_injective (by simp) (QuotientGroup.mk'_surjective Δ)
  choose _ hom τof using hτ
  simp only [QuotientGroup.mk'_apply] at hom τof
  have key : ∀ n ≤ g + 1, ∃ H : Module.End R (Φ.res Δ.subtype).Ch, (∀ x, H x ∈ DifferentialGrading.X (n : ℕ)) ∧ (∀ (γ : Γ) x, H (τ γ x) = τ γ (H x)) ∧
      ∀ x ∈ DifferentialGrading.X (n : ℕ), d (H (d x)) = d x := by
    intro n l
    induction n with
    | zero => exact ⟨0, fun _ => zero_mem _, by simp, fun x m => by simpa [w.isDifferentialGraded₂.neg, eq_comm] using w.isDifferentialGraded₂.d_mem m⟩
    | succ n ih =>
      obtain ⟨H, deg, eqv, k⟩ := ih (by omega)
      let T := 1 - H * D _
      let p (s : List I) a y := y ∈ DifferentialGrading.X (n + 1) ∧ (s.length = n + 1 → d y = T (of _ s a))
      obtain ⟨F, nil, lin, Fe, hF⟩ := v.exists_eqv (τ.comp (QuotientGroup.mk' Δ)) (fun s a y => p s a y ∧ (a ∈ Φ.null s → y = 0))
        (fun γ s a m y ⟨u, u'⟩ => ⟨⟨by simpa using (hom γ).deg u.1, fun l => by simp [← τof, (hom γ).comm, u.2 (by simpa using l), T, eqv]⟩, fun k => by
          have := v.null_act γ⁻¹ _ _ k
          rw [v.list_inv, ← v.ρ_mul, inv_mul_cancel, v.ρ_one] at this
          rw [u' this, map_zero]⟩) fun s e => by
        refine LinOn.exists_of_rel (pr s e) (p s) (fun r a ha b hb x y u u' => ⟨add_mem (w.isDifferentialGraded₂.smul_mem r u.1) u'.1, fun l => ?_⟩)
          (fun a _ m => ⟨zero_mem _, fun _ => by rw [of_null (Φ := Φ.res Δ.subtype) m, map_zero, map_zero]⟩) fun a m => ?_
        · simp only [((Φ.res Δ.subtype).isCo_of.lin s).comb r ha hb, map_add, d_smul, map_smul, u.2 l, u'.2 l]
        by_cases ls : s.length = n + 1; swap; exact ⟨0, zero_mem _, fun e => (ls e).elim⟩
        have m : (Φ.res Δ.subtype).of s a ∈ DifferentialGrading.X n := of_mem (by omega)
        have m' : T (of _ s a) ∈ DifferentialGrading.X n := sub_mem m (deg _)
        exact (w.isDifferentialGraded₂.exists_homog m' (ex n (by omega) _ m' (by simp [T, k _ m]))).imp fun _ u => ⟨u.1, fun _ => u.2⟩
      have co : (Φ.res Δ.subtype).IsCo F := ⟨nil, lin, fun s a m k => if e : s = [] then e ▸ nil a else (hF s e a m).2 k,
        fun γ s a _ _ => (Fe γ s a).trans (by simp [(QuotientGroup.eq_one_iff _).2 γ.2])⟩
      refine ⟨desc _ F, Ch.ind' (by simp) (fun s e a m => ?_) fun x y a b => by simpa only [map_add] using add_mem a b,
        fun γ => Ch.ind (fun s a m => ?_) fun x y a b => by simp only [map_add, a, b], fun x m => ?_⟩
      rotate_left
      · rw [co.desc_of m]; exact (hF s e a m).1.1
      · rw [τof, co.desc_of m, co.desc_of (v.sub_act γ s a m)]; exact Fe γ s a
      · refine (sub_eq_zero.1 <| mem_of_deg (S := ⊥) (D _ * desc _ F - T) (fun s a m l => sub_eq_zero.2 ?_) (w.isDifferentialGraded₂.d_mem m)).trans ?_
        · exact (congrArg d (co.desc_of m)).trans ((hF s (List.ne_nil_of_length_pos (by omega)) a m).1.2 (by omega))
        · change _ - H (d (d x)) = _; rw [w.isDifferentialGraded₂.dd, map_zero, sub_zero]; rfl
  obtain ⟨H, -, eqv, k⟩ := key _ le_rfl
  set η := fun (t : List I) a => if t.length = g + 2 then c t a else 0
  have ηm (s a) (m : a ∈ Φ.sub s) : η s a ∈ S := by
    simp only [η]; split_ifs with l; exacts [h.sub s s (by simp) l a m, zero_mem _]
  have ηe (γ s a) (m : a ∈ Φ.sub s) : η (s.map (Φ.act γ)) (Φ.ρ γ a) = σ γ (η s a) := by
    simp only [η, List.length_map]; split_ifs with l; exacts [h.eqv γ s l a m, (map_zero _).symm]
  have co : (Φ.res Δ.subtype).IsCo η := ⟨by simp [η], fun s => .of_comb fun r a ha b hb => by
      simp only [η]; split_ifs with l; exacts [(h.lin s l).comb r ha hb, by simp],
    fun s a m n => ite_eq_right_iff.2 fun l => h.null s s (by simp) l a m n, fun γ s a m _ => (ηe γ s a m).trans (tr _ γ.2 _ (ηm s a m))⟩
  have Em : ∀ x, (Φ.res Δ.subtype).desc η x ∈ S :=
    Ch.ind (fun s a m => by rw [co.desc_of m]; exact ηm s a m) fun x y a b => by simpa only [map_add] using add_mem a b
  have Ee (γ : Γ) : ∀ x, desc _ η (τ γ x) = σ γ (desc _ η x) :=
    Ch.ind (fun s a m => by rw [τof, co.desc_of m, co.desc_of (v.sub_act γ s a m), ηe γ s a m]) fun x y a b => by simp only [map_add, a, b]
  refine ⟨fun t a => desc _ η (H (of _ t a)), ⟨fun _ _ => rfl, fun t _ => ((isCo_of _).post (desc _ η ∘ₗ H)).lin t,
    fun γ t _ a _ => by rw [← τof, eqv, Ee]; rfl, fun _ _ _ _ _ _ => Em _, fun s t u l a _ n => ?_⟩, fun t l a m => ?_⟩
  · rw [of_null (Φ := Φ.res Δ.subtype) (v.null_anti (List.ne_nil_of_length_pos (by omega)) u n)]; simp
  · have := z (of _ t a - H (d (of _ t a))) (by rw [map_sub, k _ (of_mem (by omega)), sub_self])
    rw [map_sub, sub_eq_zero, co.desc_of m, w.d_of m, map_cob, map_cob] at this
    exact (if_pos l).symm.trans this

variable [DifferentialGrading M] (Φ) (τ : Representation R Γ M) (car : List I → Submodule R M) (e : ℤ)

structure IsLocal (F : List I → A → M) : Prop where
  nil : ∀ a, F [] a = 0
  lin : ∀ s, LinOn (Φ.sub s) (F s)
  deg : ∀ s, ∀ a ∈ Φ.sub s, F s a ∈ DifferentialGrading.X (s.length - 1 + e)
  mem : ∀ s, ∀ a ∈ Φ.sub s, F s a ∈ car s
  eqv : ∀ γ s, ∀ a ∈ Φ.sub s, F (s.map (Φ.act γ)) (Φ.ρ γ a) = τ γ (F s a)

structure IsLift (F : List I → A → M) : Prop extends Φ.IsLocal τ car e F where
  closed : ∀ s, ∀ a ∈ Φ.sub s, d (F s a) = cob (F · a) s

def _root_.ArtinAllFields.Ch.Bounds (S : Submodule R M) (e : ℤ) (x : M) : Prop := ∃ y ∈ S, y ∈ DifferentialGrading.X (e + 1) ∧ d y = x

structure IsCarrier : Prop where
  valid : Φ.Valid
  proj : ∀ s, s ≠ [] → Module.Projective R (Φ.sub s)
  isDG : IsDifferentialGraded R M
  hom : ∀ γ, IsHom 0 (τ γ)
  mono : ∀ ⦃t s⦄, t ≠ [] → t ⊆ s → car t ≤ car s
  eqv : ∀ γ s, ∀ x ∈ car s, τ γ x ∈ car (s.map (Φ.act γ))
  exact : ∀ s, s ≠ [] → Φ.sub s ≠ ⊥ → ∀ n > e, ∀ x ∈ car s, x ∈ DifferentialGrading.X n → d x = 0 → Bounds (car s) n x

variable {Φ τ car e}

theorem IsLocal.zero : Φ.IsLocal τ car e fun _ _ => 0 := ⟨by simp, fun _ => ⟨by simp, by simp⟩, by simp, by simp, by simp⟩

theorem IsLocal.add {F G} (h : Φ.IsLocal τ car e F) (k : Φ.IsLocal τ car e G) : Φ.IsLocal τ car e fun s a => F s a + G s a :=
  ⟨by simp [h.nil, k.nil], fun s => .of_comb fun r a x b y => by rw [(h.lin s).comb r x y, (k.lin s).comb r x y]; module,
    fun s a m => add_mem (h.deg s a m) (k.deg s a m), fun s a m => add_mem (h.mem s a m) (k.mem s a m),
    fun γ s a m => by simp [h.eqv γ s a m, k.eqv γ s a m]⟩

theorem IsLocal.zsmul {F} (h : Φ.IsLocal τ car e F) (n : ℤ) : Φ.IsLocal τ car e fun s a => n • F s a :=
  ⟨by simp [h.nil], fun s => .of_comb fun r a x b y => by rw [(h.lin s).comb r x y]; module,
    fun s a m => zsmul_mem (h.deg s a m) n, fun s a m => zsmul_mem (h.mem s a m) n, fun γ s a m => by simp [h.eqv γ s a m]⟩

theorem IsLift.add {F G} (h : Φ.IsLift τ car e F) (k : Φ.IsLift τ car e G) : Φ.IsLift τ car e fun s a => F s a + G s a :=
  ⟨h.1.add k.1, fun s a m => by rw [map_add, cob_add, h.closed s a m, k.closed s a m]⟩

theorem IsLift.zsmul {F} (h : Φ.IsLift τ car e F) (n : ℤ) : Φ.IsLift τ car e fun s a => n • F s a :=
  ⟨h.1.zsmul n, fun s a m => by rw [map_zsmul, cob_smul, h.closed s a m]⟩

theorem IsLift.sub {F G} (h : Φ.IsLift τ car e F) (k : Φ.IsLift τ car e G) : Φ.IsLift τ car e fun s a => F s a - G s a := by
  simpa [sub_eq_add_neg] using h.add (k.zsmul (-1))

theorem IsLocal.byLength {F : ℕ → List I → A → M} (h : ∀ n, Φ.IsLocal τ car e (F n)) : Φ.IsLocal τ car e fun s => F s.length s :=
  ⟨(h _).nil, fun s => (h _).lin s, fun s => (h _).deg s, fun s => (h _).mem s,
    fun γ s => by simpa only [List.length_map] using (h s.length).eqv γ s⟩

theorem IsCarrier.local_cob (h : Φ.IsCarrier τ car e) {k F} (hF : Φ.IsLocal τ car (k + 1) F) : Φ.IsLocal τ car k fun s a => cob (F · a) s := by
  have v := h.valid
  refine ⟨fun _ => rfl, fun s => .of_comb fun r a m b m' => ?_, fun s a m => cob_mem ?_, fun s a m => cob_mem ?_, fun γ s a m => ?_⟩
  on_goal 1 => rw [← cob_smul, ← cob_add]; apply cob_congr
  on_goal 4 => rw [cob_map, map_cob]; apply cob_congr
  all_goals intro t u l; by_cases n : t = []; (· simp [n, hF.nil]); have m := v.sub_anti n u m
  · exact (hF.lin t).comb r m (v.sub_anti n u m')
  · convert hF.deg t a m using 2; omega
  · exact h.mono n u (hF.mem t a m)
  · exact hF.eqv γ t a m

theorem IsCarrier.exists_local (h : Φ.IsCarrier τ car e) (k : ℤ) (n : ℕ) (p : List I → A → M → Prop)
    (inv : ∀ s, s.length = n + 1 → ∀ γ, ∀ a ∈ Φ.sub s, ∀ x, p s a x → p (s.map (Φ.act γ)) (Φ.ρ γ a) (τ γ x))
    (lin : ∀ s, s.length = n + 1 → ∀ r : R, ∀ a ∈ Φ.sub s, ∀ b ∈ Φ.sub s, ∀ x y, p s a x → p s b y → p s (r • a + b) (r • x + y))
    (ex : ∀ s, s.length = n + 1 → ∀ a ∈ Φ.sub s, ∃ x ∈ car s, x ∈ DifferentialGrading.X (s.length - 1 + k) ∧ p s a x) :
    ∃ F, Φ.IsLocal τ car k F ∧ ∀ s, s.length = n + 1 → ∀ a ∈ Φ.sub s, p s a (F s a) := by
  let q s a x := x ∈ car s ∧ x ∈ DifferentialGrading.X (s.length - 1 + k) ∧ (s.length = n + 1 → p s a x)
  have lin' (s) (r : R) (a ha b hb x y) (u : q s a x) (w : q s b y) : q s (r • a + b) (r • x + y) :=
    ⟨add_mem (Submodule.smul_mem _ r u.1) w.1, add_mem (h.isDG.smul_mem r u.2.1) w.2.1, fun l => lin s l r a ha b hb x y (u.2.2 l) (w.2.2 l)⟩
  have ex' (s a) (m : a ∈ Φ.sub s) : ∃ x, q s a x :=
    if l : s.length = n + 1 then (ex s l a m).imp fun _ u => ⟨u.1, u.2.1, fun _ => u.2.2⟩ else ⟨0, by simp [q, l]⟩
  obtain ⟨F, nil, l, eqv, u⟩ := h.valid.exists_eqv τ q (fun γ s a m x u => ⟨h.eqv γ s x u.1, by simpa using (h.hom γ).deg u.2.1,
      by rw [List.length_map]; exact fun l => inv s l γ a m x (u.2.2 l)⟩) fun s ne => by
    have := h.proj s ne
    obtain ⟨f, a, b⟩ := LinOn.exists_of_rel (S := Φ.sub s) (Z := ⊥) (.of_equiv (Submodule.quotEquivOfEqBot _ (by simp)).symm) (q s) (lin' s)
      (fun a m (z : a = 0) => (ex' s a m).elim fun x u => by simpa [z] using lin' s (-1) a m a m x x u u) (ex' s)
    exact ⟨f, a, fun a m => (b a m).1⟩
  exact ⟨F, ⟨nil, l, fun s a m => if n : s = [] then by simp [n, nil] else (u s n a m).2.1,
    fun s a m => if n : s = [] then by simp [n, nil] else (u s n a m).1, fun γ s a _ => eqv γ s a⟩,
    fun s l a m => (u s (List.ne_nil_of_length_pos (by omega)) a m).2.2 l⟩

def Solves (Φ : Sys R Γ I A) (ε : ℤ) (F H : List I → A → M) (n : ℕ) : Prop :=
  ∀ s, s.length ≤ n → ∀ a ∈ Φ.sub s, d (H s a) = F s a + ε • cob (H · a) s

theorem IsCarrier.step (h : Φ.IsCarrier τ car e) {k ε F H n} (hF : Φ.IsLocal τ car k F) (hH : Φ.IsLocal τ car (k + 1) H) (sol : Φ.Solves ε F H n)
    (ob : ∀ s, s.length = n + 1 → ∀ a ∈ Φ.sub s, Bounds (car s) (s.length - 1 + k) (F s a + ε • cob (H · a) s)) :
    ∃ H', (Φ.IsLocal τ car (k + 1) H' ∧ Φ.Solves ε F H' (n + 1)) ∧ ∀ s, s.length ≤ n → H' s = H s := by
  have o := hF.add ((h.local_cob hH).zsmul ε)
  obtain ⟨G, hG, u⟩ := h.exists_local (k + 1) n (fun s a x => d x = F s a + ε • cob (H · a) s)
    (fun s _ γ a m x u => by rw [(h.hom γ).comm, u, o.eqv γ s a m])
    (fun s _ r a ha b hb x y u w => by rw [map_add, h.isDG.d_smul, u, w, (o.lin s).comb r ha hb]) (by simpa only [Bounds, add_assoc] using ob)
  refine ⟨_, ⟨.byLength (F := fun i => if i ≤ n then H else G) fun i => by split_ifs <;> assumption, fun s l a m => ?_⟩, fun s l => by simp [l]⟩
  rw [cob_congr (c' := (H · a)) fun t _ _ => by simp [show t.length ≤ n by omega]]
  split_ifs with i; exacts [sol s i a m, u s (by omega) a m]

theorem IsCarrier.extend (h : Φ.IsCarrier τ car e) {k ε F H n} (hF : Φ.IsLocal τ car k F) (hH : Φ.IsLocal τ car (k + 1) H) (sol : Φ.Solves ε F H n)
    (cl : ∀ s, ∀ a ∈ Φ.sub s, d (F s a) + ε • cob (F · a) s = 0) (le : e ≤ n + k)
    (ob : ∀ s, s.length = n + 1 → ∀ a ∈ Φ.sub s, Bounds (car s) (s.length - 1 + k) (F s a + ε • cob (H · a) s)) :
    ∃ H', Φ.IsLocal τ car (k + 1) H' ∧ (∀ s, ∀ a ∈ Φ.sub s, d (H' s a) = F s a + ε • cob (H' · a) s) ∧ ∀ s, s.length ≤ n → H' s = H s := by
  obtain ⟨H₁, u, old⟩ := h.step hF hH sol ob
  let Q i H := Φ.IsLocal τ car (k + 1) H ∧ Φ.Solves ε F H (n + 1 + i)
  have step (i H) (q : Q i H) := h.step hF q.1 q.2 fun s l a m => by
    have o := hF.add ((h.local_cob q.1).zsmul ε)
    by_cases b : Φ.sub s = ⊥
    · obtain rfl : a = 0 := by simpa [b] using m
      exact ⟨0, zero_mem _, zero_mem _, (map_zero _).trans (o.lin s).zero.symm⟩
    refine h.exact s (List.ne_nil_of_length_pos (by omega)) b _ (by omega) _ (o.mem s a m) (o.deg s a m) ?_
    rw [map_add, map_zsmul, map_cob, cob_congr (c' := fun t => F t a + ε • cob (H · a) t) fun t u _ => ?_]
    · simpa [cob_add, cob_smul] using cl s a m
    · by_cases z : t = []; simp [z, hF.nil, q.1.nil]; exact q.2 t (by omega) a (h.valid.sub_anti z u m)
  choose! S x y using step
  let G (i : ℕ) : List I → A → M := i.rec H₁ S
  have q (i) : Q i (G i) := i.rec u fun i => x i _
  refine ⟨_, .byLength fun i => (q i).1, fun s a m => ?_, fun s l => ?_⟩
  · rw [(q _).2 s (by omega) a m]
    congr 2
    exact cob_congr fun t _ l => by rw [← l]; exact congrFun (y _ _ (q t.length) t (by omega)) a
  · exact Nat.rec (motive := fun i => G i s = H s) (old s l) (fun i => (y _ _ (q i) s (by omega)).trans) _

theorem _root_.ArtinAllFields.Ch.Bounds.comb (h : IsDifferentialGraded R M) {S : Submodule R M} {x y : M} (r : R) : Bounds S e x → Bounds S e y → Bounds S e (r • x + y) :=
  fun ⟨a, m, k, u⟩ ⟨b, m', k', u'⟩ => ⟨r • a + b, add_mem (S.smul_mem r m) m', add_mem (h.smul_mem r k) k', by simp [h.d_smul, u, u']⟩

theorem IsCarrier.exists_lift (h : Φ.IsCarrier τ car e) (z : I → A → M) (mem : ∀ i, ∀ a ∈ Φ.sub [i], z i a ∈ car [i] ∧ z i a ∈ DifferentialGrading.X e ∧ d (z i a) = 0)
    (lin : ∀ i (r : R), ∀ a ∈ Φ.sub [i], ∀ b ∈ Φ.sub [i], Bounds (car [i]) e (z i (r • a + b) - (r • z i a + z i b)))
    (eqv : ∀ γ i, ∀ a ∈ Φ.sub [i], Bounds (car [Φ.act γ i]) e (z (Φ.act γ i) (Φ.ρ γ a) - τ γ (z i a)))
    (edge : ∀ i j, ∀ a ∈ Φ.sub [i, j], Bounds (car [i, j]) e (z j a - z i a)) :
    ∃ F, Φ.IsLift τ car e F ∧ ∀ i, ∀ a ∈ Φ.sub [i], Bounds (car [i]) e (F [i] a - z i a) := by
  have one {p : List I → Prop} (h : ∀ i, p [i]) (s : List I) (l : s.length = 0 + 1) : p s := by
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 l; exact h i
  obtain ⟨H, hH, u⟩ := h.exists_local e 0 (fun s a x => ∀ i ∈ s, Bounds (car s) e (x - z i a))
    (one fun i γ a m x u => List.forall_mem_singleton.2 (by
      obtain ⟨y, p, q, r⟩ := u i (by simp)
      simpa [(h.hom γ).comm, r] using (eqv γ i a m).comb h.isDG (-1) ⟨_, h.eqv γ _ _ p, by simpa using (h.hom γ).deg q, rfl⟩))
    (one fun i r a ha b hb x y u w => List.forall_mem_singleton.2 (by
      convert (lin i r a ha b hb).comb h.isDG (-1) ((u i (by simp)).comb h.isDG r (w i (by simp))) using 1; module))
    (one fun i a m => ⟨_, (mem i a m).1, by simpa using (mem i a m).2.1, List.forall_mem_singleton.2 ⟨0, by simp⟩⟩)
  replace u (i a m) := u [i] rfl a m i (by simp)
  obtain ⟨F, x, y, w⟩ := h.extend (k := e - 1) (ε := 1) (n := 1) (H := H) .zero (by simpa using hH) (fun s l a m => by
    match s with
    | [] => simp [hH.nil]
    | [i] => obtain ⟨y, _, _, k⟩ := u i a m; simpa [k, (mem i a m).2.2, cob_cons, hH.nil] using h.isDG.dd y) (by simp) (by simp) fun s l a m => by
      have k (i) (mi : [i] ⊆ s) : Bounds (car s) e (H [i] a - z i a) :=
        (u i a (h.valid.sub_anti (by simp) mi m)).imp fun _ k => ⟨h.mono (by simp) mi k.1, k.2⟩
      obtain ⟨i, j, rfl⟩ := List.length_eq_two.1 l
      simpa [cob_cons] using (k i (by simp)).comb h.isDG (-1) ((k j (by simp)).comb h.isDG 1 (edge i j a m))
  exact ⟨F, ⟨by simpa using x, by simpa using y⟩, fun i => w [i] le_rfl ▸ u i⟩

theorem IsCarrier.exists_null (h : Φ.IsCarrier τ car e) {F} (hF : Φ.IsLift τ car e F) (z : ∀ i, ∀ a ∈ Φ.sub [i], Bounds (car [i]) e (F [i] a)) :
    ∃ H, Φ.IsLocal τ car (e + 1) H ∧ ∀ s, ∀ a ∈ Φ.sub s, F s a = d (H s a) + cob (H · a) s := by
  obtain ⟨H, x, y, -⟩ := h.extend (ε := -1) (n := 0) hF.1 .zero (by simp [Solves, hF.nil]) (fun s a m => by simp [hF.closed s a m]) (by simp)
    fun s l => by obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 l; simpa using z i
  exact ⟨H, x, fun s a m => by simp [y s a m]⟩

theorem Valid.bounds_over (v : Φ.Valid) {V : Set I} {r : I → I} (h : Φ.IsMap Φ id r id) (into : ∀ i, r i ∈ V) (fix : ∀ i ∈ V, r i = i)
    {y : Φ.Ch} (m : d y ∈ Φ.chainsOnVertices V) (deg : d y ∈ DifferentialGrading.X e) : Bounds (Φ.chainsOnVertices V) e (d y) := by
  obtain ⟨x, k, u⟩ := v.isDifferentialGraded₂.exists_homog deg ⟨y, rfl⟩
  refine ⟨Φ.map Φ r id x, Ch.ind (fun s a m => ?_) (fun _ _ a b => by simpa using add_mem a b) x, by simpa using (h.isHom v v).deg k, ?_⟩
  swap
  · exact Submodule.subset_span ⟨_, _, by simp [into], (h.map_of m).symm⟩
  rw [(h.isHom v v).comm, u]
  refine LinearMap.eqOn_span (g := .id) ?_ m
  rintro _ ⟨s, a, w, rfl⟩
  by_cases m : a ∈ Φ.sub s
  · rw [h.map_of m, List.map_congr_left fun i m => fix i (w i m)]; simp
  · simp [of_eq_zero (.inr (.inl m))]

end ArtinAllFields.Ch.Sys
