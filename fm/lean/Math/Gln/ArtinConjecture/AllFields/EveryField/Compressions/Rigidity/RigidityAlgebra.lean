import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.PolynomialKernels
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Rat.CompressionRigidity
open RankInduction₂.Purity₃ TowerConstituents
variable {T R k B L P : Type} [CommRing T] [CommRing R] [Field k] [Ring B] [Algebra R B] [Ring P] [Algebra T P]

def scaled (u : L → T) : Pol T L →+* Pol T L := ev (.id T) fun l => u l • X T l

theorem ev_smul (g : T →+* R) (ρ : L → B) (a : T) (x) : ev g ρ (a • x) = g a • ev g ρ x := by rw [Algebra.smul_def, map_mul, ev_C, Algebra.smul_def]

theorem on_words {O : Type*} [Ring O] (o : O →+* B) (N : Submonoid (Bool → O)) {Z Z' f : B} (h : ∀ G ∈ N, Z * o (G false) * Z' = Z' * o (G true) * f) (g : T →+* R) {ρ : L → B}
    {u : L → T} (sp : ∀ l, ρ l ∈ Submodule.span R (o '' {x | ∃ G ∈ N, ∀ e, o (G e) = cond e (g (u l)) 1 • o x})) (x) :
    Z * ev g ρ x * Z' = Z' * ev g ρ (scaled u x) * f := by
  let N' := N.map (o.toMonoidHom.compLeft Bool)
  let E : Pol T L →+* Bool → B := RingHom.pi fun e => cond e ((ev g ρ).comp (scaled u)) (ev g ρ)
  have m : E x ∈ Algebra.adjoin R (N' : Set (Bool → B)) := by
    induction x using TowerConstituents.ind with
    | C r => convert Subalgebra.algebraMap_mem _ (g r); ext (_ | _) <;> simp only [E, RingHom.pi_apply, cond, scaled, RingHom.comp_apply, ev_C] <;> rfl
    | add _ _ a b => rw [map_add]; exact add_mem a b
    | mul _ _ a b => rw [map_mul]; exact mul_mem a b
    | X l =>
      rw [show E (X T l) = fun e => cond e (g (u l)) 1 • ρ l by ext (_ | _) <;> simp [E, scaled, ev_smul]]
      exact (Submodule.span_le (p := (Algebra.adjoin R (N' : Set (Bool → B))).toSubmodule.comap (.pi fun e => cond e (g (u l)) 1 • .id))).2
        (by rintro _ ⟨_, ⟨G, m, e⟩, rfl⟩; exact Algebra.subset_adjoin (R := R) ⟨G, m, funext e⟩) (sp l)
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, N'.closure_eq] at m
  exact Submodule.span_induction (p := fun (G : Bool → B) _ => Z * G false * Z' = Z' * G true * f) (by rintro _ ⟨G, m, rfl⟩; exact h G m) (by simp)
    (fun _ _ _ _ a b => by simp [mul_add, add_mul, a, b]) (fun _ _ _ a => by simp [a]) m

theorem swap_eq (ψ : Pol T L →+* B) {s : T →+* k} {θ : L → k} (le : ∀ x, ψ x = 0 → ev s θ x = 0) {u : L → T} (inj : ∀ l, s (u l) = 1 → u l = 1)
    (ne : ∀ l, ∃ l', u l' = u l ∧ θ l' ≠ 0) {Z Z' f} {c : T} (e : scaled u Z' = c • Z') (n : ev s θ Z ≠ 0) (n' : ev s θ Z' ≠ 0)
    (h : ∀ x, ψ Z * ψ x * ψ Z' = ψ Z' * ψ (scaled u x) * f) (x y) : ψ (Z * x * Z' * y * Z') = ψ (Z' * x * Z * y * Z') := by
  have key (x y) : ψ (Z * x * Z' * y * Z') = ψ (c • Z' * scaled u x * Z * y * Z') := by
    have a := h (x * Z' * y)
    have b := congrArg (ψ (c • Z' * scaled u x) * ·) (h y)
    rw [← ψ.map_mul Z', show Z' * scaled u (x * Z' * y) = c • Z' * scaled u x * Z' * scaled u y by simp [e, mul_assoc]] at a
    simp only [map_mul, mul_assoc] at a b ⊢
    rw [a, b]
  have th (x) : ev s θ x = s c * ev s θ (scaled u x) := by
    have := le _ ((map_sub ..).trans (sub_eq_zero.2 (key x 1)))
    simp only [map_sub, map_mul, ev_smul, map_one, smul_eq_mul] at this
    exact mul_left_cancel₀ (mul_ne_zero n (mul_ne_zero n' n')) (by linear_combination this)
  have one : s c = 1 := by simpa using (th 1).symm
  have un (l) : u l = 1 := by
    obtain ⟨l', e, n⟩ := ne l
    exact inj l (by simpa [one, scaled, ev_smul, n, e] using (th (X T l')).symm)
  rw [key, ← e, show scaled u = .id _ from TowerConstituents.ext (fun _ => ev_C _) fun l => by simp [scaled, un]]; rfl

theorem eq_zero_of_nil (M : GeometricPointModule T L) (s : M.Simple) {D} (h : ∀ t, IsNilpotent (ev M.g M.ρ (D * t))) : ev M.g M.ρ D = 0 := by
  have tr (y : Module.End M.k M.V) : LinearMap.trace M.k _ (ev M.g M.ρ D * y) = 0 := by
    have m : y ∈ (Algebra.adjoin M.k (Set.range M.ρ)).toSubmodule := s.ge trivial
    rw [Algebra.adjoin_eq_span] at m
    refine LinearMap.eqOn_span (f := LinearMap.trace M.k _ ∘ₗ .mulLeft M.k (ev M.g M.ρ D)) (g := 0) (fun y m => ?_) m
    obtain ⟨t, rfl⟩ := (Submonoid.closure_le (S := MonoidHom.mrange (ev M.g M.ρ))).2 (Set.range_subset_iff.2 fun l => ⟨_, ev_X l⟩) m
    simpa using (LinearMap.isNilpotent_trace_of_isNilpotent (h t)).eq_zero
  refine LinearMap.ext fun x => (Module.forall_dual_apply_eq_zero_iff M.k _).1 fun l => ?_
  rw [← tr (l.smulRight x), show ev M.g M.ρ D * l.smulRight x = l.smulRight (ev M.g M.ρ D x) by ext; simp, LinearMap.trace_smulRight]

theorem nil_of_swap {g : T →+* R} (φ : P →ₛₗ[g] R) (pr : ∀ x y x' y', (∀ t, φ (x * t * y) = φ (x' * t * y')) → φ x * φ y = φ x' * φ y') {Z Z' : P} (un : IsUnit (φ Z'))
    (h : ∀ t x y, φ (t * (Z * x * Z' * y * Z')) = φ (t * (Z' * x * Z * y * Z'))) {a b : T} {m : ℕ} (z : φ (a • Z - b • Z') ^ m = 0) (t x y) :
    φ (x * ((a • Z - b • Z') * t) ^ m * y) = 0 := by
  have h₁ (t x) : φ (t * Z * x * Z') = φ (t * Z' * x * Z) := un.mul_right_cancel (pr _ _ _ _ fun y => by simpa only [mul_assoc] using h t x y)
  have h₂ (x y) : φ Z' * φ (x * (a • Z - b • Z') * y) = φ (a • Z - b • Z') * φ (x * Z' * y) := by
    have := pr (x * Z * y) Z' (x * Z' * y) Z fun t => by simpa only [mul_assoc] using h₁ x (y * t)
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, map_sub, map_smulₛₗ, smul_eq_mul]
    linear_combination g a * this
  generalize a • Z - b • Z' = D at *
  rw [← zero_dvd_iff, ← z]
  clear z
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [← un.dvd_mul_left, show x * (D * t) ^ (m + 1) * y = x * D * (t * (D * t) ^ m * y) by simp only [pow_succ', mul_assoc], h₂, pow_succ']
    exact mul_dvd_mul_left _ (by simpa only [mul_assoc] using ih (x * Z' * t))

structure Link [IsLocalRing R] {g : T →+* R} (φ : Pol T L →ₛₗ[g] R) (ψ : Pol T L →+* B) (M : GeometricPointModule T L) (θ : L → M.k) : Prop where
  art : IsArtinianRing R
  simple : M.Simple
  le : ∀ x, ψ x = 0 → φ x = 0
  proj : ∀ x y x' y', (∀ t, φ (x * t * y) = φ (x' * t * y')) → φ x * φ y = φ x' * φ y'
  res : ∀ x, φ x ∈ IsLocalRing.maximalIdeal R ↔ ev M.g θ x = 0
  rat : ∀ l, ∃ a c, θ l = M.g a / M.g c
  ker : ∀ f, (∀ x y, φ (x * f * y) = 0) → ev M.g M.ρ f = 0

namespace Link
variable [IsLocalRing R] {g : T →+* R} {φ : Pol T L →ₛₗ[g] R} {ψ : Pol T L →+* B} {M : GeometricPointModule T L} {θ : L → M.k} (h : Link φ ψ M θ)
include h

theorem zero {x} (z : ψ x = 0) : ev M.g M.ρ x = 0 ∧ ev M.g θ x = 0 := ⟨h.ker _ fun _ _ => h.le _ (by simp [z]), (h.res _).1 (h.le _ z ▸ zero_mem _)⟩

theorem rigid {Z Z'} (ne : ev M.g θ Z' ≠ 0) (sw : ∀ x y, ψ (Z * x * Z' * y * Z') = ψ (Z' * x * Z * y * Z')) :
    ev M.g θ Z • ev M.g M.ρ Z' = ev M.g θ Z' • ev M.g M.ρ Z := by
  have rat (x) : ev M.g θ x ∈ Subfield.closure (M.g.range : Set M.k) := by
    have of (a) : M.g a ∈ Subfield.closure (M.g.range : Set M.k) := Subfield.subset_closure ⟨a, rfl⟩
    induction x using TowerConstituents.ind with
    | C r => rw [ev_C]; exact of r
    | X l => obtain ⟨a, c, e⟩ := h.rat l; rw [ev_X, e]; exact div_mem (of a) (of c)
    | add _ _ a b => rw [map_add]; exact add_mem a b
    | mul _ _ a b => rw [map_mul]; exact mul_mem a b
  obtain ⟨a, b, n, e⟩ : ∃ a b, M.g a ≠ 0 ∧ M.g b / M.g a = ev M.g θ Z / ev M.g θ Z' := by
    have := Subfield.mem_closure_iff.1 (div_mem (rat Z) (rat Z'))
    rw [Subring.closure_eq] at this
    obtain ⟨_, ⟨b, rfl⟩, _, ⟨a, rfl⟩, e⟩ := this
    exact if z : M.g a = 0 then ⟨1, 0, by simp [← e, z]⟩ else ⟨a, b, z, e⟩
  rw [div_eq_div_iff n ne, mul_comm _ (M.g a)] at e
  have := h.art
  obtain ⟨m, z⟩ := Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.2 ((h.res (a • Z - b • Z')).2 (by simp [ev_smul, e]))
  have := eq_zero_of_nil M h.simple fun t => ⟨m, (map_pow ..).symm.trans <| h.ker _ <| nil_of_swap φ h.proj (not_not.1 (mt (h.res _).1 ne))
    (fun t x y => by rw [← sub_eq_zero, ← map_sub]; exact h.le _ (by rw [map_sub, ψ.map_mul t, ψ.map_mul t, sw, sub_self])) z t⟩
  rw [map_sub, ev_smul, ev_smul, sub_eq_zero] at this
  rw [← smul_right_inj n, smul_smul, ← e, smul_comm (M.g a), this, smul_smul, mul_comm]
end Link

open CategoryTheory HomologicalComplex
variable (Y : ArtinAllFields.OperatorCalculus.Cx R) (j : ℤ)

def onH : End Y →ₐ[R] Module.End R (Y.homology j) := .ofLinearMap ⟨⟨fun f => (homologyMap f j).hom, fun f g => congrArg ModuleCat.Hom.hom (homologyMap_add f g j)⟩,
  fun r f => congrArg ModuleCat.Hom.hom (ShortComplex.homologyMap_smul ((shortComplexFunctor _ _ j).map f) r)⟩
  (congrArg ModuleCat.Hom.hom (homologyMap_id Y j)) fun f g => congrArg ModuleCat.Hom.hom (homologyMap_comp g f j)

variable {Y j} in
theorem pair_eq_zero {v} {ℓ : Y.X j →ₗ[R] R} (cyc : (Y.d j (j + 1)).hom v = 0) (co : ℓ ∘ₗ (Y.d (j - 1) j).hom = 0) {f : Y ⟶ Y} (z : onH Y j f = 0) : ℓ ((f.f j).hom v) = 0 := by
  let a : .of R R ⟶ Y.X j := ModuleCat.ofHom (.toSpanSingleton R _ v)
  let b : Y.X j ⟶ .of R R := ModuleCat.ofHom ℓ
  have : a ≫ f.f j ≫ b = 0 := by
    simpa using congrArg (fun t => Y.liftCycles a (j + 1) (by simp) (by ext; simpa [a]) ≫ Y.homologyπ j ≫ t ≫ Y.homologyι j ≫
      Y.descOpcycles b (j - 1) (by simp) (ModuleCat.hom_ext co)) (ModuleCat.hom_ext z : homologyMap f j = 0)
  simpa [a, b] using congrArg (·.hom 1) this

end ArtinAllFields.EF.Rat.CompressionRigidity
