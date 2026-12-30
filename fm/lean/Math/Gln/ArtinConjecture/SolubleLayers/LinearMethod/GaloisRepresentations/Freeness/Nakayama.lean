import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Freeness.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.BlockMinors
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L.Rep.Free
open ArtinSoluble.R ArtinSoluble.R.Divides ArtinSoluble.R.Bundle Function
variable {A A' C P G E E' : Type} [CommRing A] [CommRing A'] [CommRing C] [Group G] {u : A} [AddCommGroup E] [AddCommGroup E']
  {W : Bundle u P G} {B N : Subgroup G} [Fintype (G ⧸ N)] {Q : Finset P} {T : Submonoid A} {m : ℕ} {v : P ⊕ P → G → E}

def pair [Module A E] (z : Q ⊕ Q → G ⧸ N → A) : (P ⊕ P → G → E) →+ E :=
  .mk' (fun v => ∑ i, ∑ g, z i g • v (i.map (↑) (↑)) g.out) fun _ _ => by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]

section
variable [Module A E] {z : Q ⊕ Q → G ⧸ N → A}
theorem pair_apply : pair z v = ∑ i, ∑ g, z i g • v (i.map (↑) (↑)) g.out := rfl

theorem pair_push [Module A E'] (φ : E →ₗ[A] E') : pair z (push φ v) = φ (pair z v) := by simp [pair_apply]

theorem pair_map [Algebra A A'] [Module A' E] [IsScalarTower A A' E] : pair (fun i g => algebraMap A A' (z i g)) v = pair z v := by
  simp [pair_apply]

theorem pair_mem (h : W.SplitOn B N Q T) (hE : Lives u m T E) (hz : Annihilates W N Q m z) (hv : W.Mem N Q v) : pair z v = 0 := by
  simpa [pair_apply] using pair_eq_zero h hE (x := fun i => ∑ g, .single g.out (z i g)) (fun w a b => by simpa using hz w a b) hv
end

variable (Q) in
open Classical in
def eqv [Module C E] (η : G →* C) : (Q ⊕ Q → E) →ₗ[C] P ⊕ P → G → E where
  toFun a i g := η g • ∑ j, (if Sum.map (↑) (↑) j = i then 1 else 0 : C) • a j
  map_add' _ _ := by ext; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c _ := by ext; simp only [Pi.smul_apply, Finset.smul_sum, smul_smul, RingHom.id_apply, mul_comm, mul_left_comm, mul_assoc]

theorem mem_iff_val {i} : i ∈ Q.disjSum Q ↔ ∃ j : Q ⊕ Q, Sum.map (↑) (↑) j = i := by cases i <;> simp

section
variable [Module C E] {η : G →* C} {a : Q ⊕ Q → E}
@[simp] theorem eqv_val (j : Q ⊕ Q) (g) : eqv Q η a (j.map (↑) (↑)) g = η g • a j := by
  classical
  have : (Sum.map ((↑) : Q → P) ((↑) : Q → P)).Injective := Subtype.val_injective.sumMap Subtype.val_injective
  simp [eqv, this.eq_iff, -Fintype.sum_sum_type]

theorem isFn_eqv (h : ∀ g ∈ B, η g = 1) : IsFn B (Q.disjSum Q) (eqv Q η a) :=
  ⟨fun i hi g => by simp [eqv, not_exists.1 (mem_iff_val.not.1 hi), -Fintype.sum_sum_type], fun i g n hn => by simp [eqv, h n hn]⟩

theorem act_eqv (g) : η g • act g (eqv Q η a) = eqv Q η a := by
  ext i h; simp [eqv, smul_smul, ← map_mul, -Fintype.sum_sum_type]

theorem eq_eqv (f : IsFn B (Q.disjSum Q) v) (h : ∀ g, η g • act g v = v) : eqv Q η (fun j => v (j.map (↑) (↑)) 1) = v := by
  ext i g
  by_cases hi : i ∈ Q.disjSum Q
  · obtain ⟨j, rfl⟩ := mem_iff_val.1 hi
    simpa using congrFun₂ (h g) (j.map (↑) (↑)) g
  · rw [f.supp i hi, (isFn_eqv (B := ⊥) (by simp)).supp i hi]

theorem pair_eqv [Algebra A C] [Module A E] [IsScalarTower A C E] (z : Q ⊕ Q → G ⧸ N → A) :
    pair z (eqv Q η a) = ∑ i, blk η z i • a i := by
  simp only [pair_apply, eqv_val, blk, Finset.sum_smul, smul_assoc]
end

variable (W E) in
def Cuts [Module A E] [Module A' E] [Module C E] (M : Subgroup G) (𝓧 : Set (Q ⊕ Q → G ⧸ N → A')) (η : G → C) : Prop :=
  ∀ v : P ⊕ P → G → E, IsFn M (Q.disjSum Q) v → (∀ g, W.Mem M Q (η g • act g v - v)) → (∀ z ∈ 𝓧, pair z v = 0) → W.Mem M Q v

variable [Algebra A A'] [Algebra A C] [Algebra A' C] [IsScalarTower A A' C] {𝓧 : Set (Q ⊕ Q → G ⧸ N → A')}

variable (W T m 𝓧) in
def Kill : Prop := ∀ {E : Type} [AddCommGroup E] [Module A E] [Module A' E] [IsScalarTower A A' E] {v : P ⊕ P → G → E},
  Lives u m T E → W.Mem N Q v → ∀ z ∈ 𝓧, pair z v = 0

variable [Module A E] [Module A' E] [Module C E] [IsScalarTower A A' E] [IsScalarTower A C E] [IsScalarTower A' C E] {η : G → C}

theorem lives (hT : ∀ t ∈ T, IsUnit (algebraMap A C t)) (k : ∀ x : E, u ^ m • x = 0) : Lives u m T E :=
  ⟨k, fun t ht => by simpa using (hT t ht).smul_bijective (β := E)⟩

theorem cuts_of_proj (π : W.Projector B N Q T m) (k : Kill W T m 𝓧) (hE : Lives u m T E)
    (H : ∀ v, π.e hE v = 0 → IsFn N (Q.disjSum Q) v → (∀ g, W.Mem N Q (η g • act g v - v)) → (∀ z ∈ 𝓧, pair z v = 0) → v = 0) :
    Cuts E W N 𝓧 η := fun v f e z => by
  have a := π.mem hE v
  rwa [sub_eq_zero.1 (H (v - π.e hE v) (by simp [π.fix hE a]) (f.sub a.isFn) (fun g => by
    convert (e g).sub (((a.act g).smul (η g)).sub a) using 1
    ext; simp [smul_sub]; abel) fun x hx => by simp [z x hx, k hE a x hx])]

theorem Cuts.up [B.Normal] (H : Cuts E W B 𝓧 η) (h : W.SplitOn B N Q T) (k : Kill W T m 𝓧) (hE : Lives u m T E) (le : N ≤ B)
    (hη : ∀ g ∈ B, η g = 1) : Cuts E W N 𝓧 η := by
  obtain ⟨π⟩ := h.projector m
  refine cuts_of_proj π k hE fun v o f e z => ?_
  have b : IsFn B (Q.disjSum Q) v := f.of_act_eq fun g hg => by
    have := π.fix hE (e g)
    rw [hη g hg, one_smul, map_sub, π.equiv hE f g hg, o] at this
    exact sub_eq_zero.1 (this.symm.trans (sub_self _))
  rwa [π.fix hE ((H v b (fun g => h.mem_of_isFn hE le le_rfl (e g) (((b.act g).smul _).sub b)) z).mono le_rfl le)] at o

theorem cuts_of_max (h : W.SplitOn B N Q T) (k : Kill W T m 𝓧) (hT : ∀ t ∈ T, IsUnit (algebraMap A C t)) (hE : Lives u m T E)
    (H : ∀ I : Ideal C, I.IsMaximal → Lives u m T (C ⧸ I) → Cuts (C ⧸ I) W N 𝓧 η) : Cuts E W N 𝓧 η := by
  obtain ⟨π⟩ := h.projector m
  refine cuts_of_proj π k hE fun v o f e z => ?_
  let M := Submodule.span C (.range fun a : Q.disjSum Q × G ⧸ N => v a.1 a.2.out)
  let w (i g) : M := ⟨v i g, by
    by_cases hi : i ∈ Q.disjSum Q
    exacts [Submodule.subset_span ⟨(⟨i, hi⟩, g), f.out i g⟩, f.supp i hi g ▸ zero_mem _]⟩
  rcases subsingleton_or_nontrivial M with s | s
  · exact funext₂ fun i g => congr($(s.elim (w i g) 0).1)
  have : Module.Finite C M := .span_of_finite _ (Set.finite_range _)
  obtain ⟨I, mx, φ, su⟩ : ∃ I : Ideal C, I.IsMaximal ∧ ∃ φ : M →ₗ[C] C ⧸ I, Surjective φ := by
    obtain ⟨J, φ, n, su⟩ := Module.exists_surjective_quotient_of_finite C M
    obtain ⟨I, mx, le⟩ := J.exists_le_maximal n
    exact ⟨I, mx, Submodule.factor le ∘ₗ φ, (Submodule.factor_surjective le).comp su⟩
  have hM : Lives u m T M := lives hT fun x => Subtype.ext (hE.kill x)
  let ι := M.subtype.restrictScalars A
  let ψ := φ.restrictScalars A
  have hI : Lives u m T (C ⧸ I) := lives hT (su.forall.2 fun x => by rw [← φ.map_smul_of_tower, hM.kill, map_zero])
  have o' : π.e hM w = 0 := funext₂ fun i g => Subtype.ext (congrFun₂ ((π.natural hM hE ι w).symm.trans o) i g)
  have := π.fix hI (H I mx hI (push ψ w) ((IsFn.of_push (φ := ι) (v := w) f rfl Subtype.val_injective).push ψ.map_zero)
    (fun g => by
      convert (h.mem_of_push (v := η g • act g w - w) hM hE ι Subtype.val_injective (e g)).push ψ using 1
      ext; simp [ψ])
    fun x hx => (pair_push (φ.restrictScalars A')).trans (by
      rw [show pair x w = 0 from Subtype.ext ((pair_push (v := w) (M.subtype.restrictScalars A')).symm.trans (z x hx)), map_zero]))
  rw [π.natural hM, o'] at this
  obtain rfl : φ = 0 := LinearMap.ext_on Submodule.span_span_coe_preimage (by
    rintro ⟨_, _⟩ ⟨a, rfl⟩
    exact (congrFun₂ this a.1 a.2.out).symm.trans ψ.map_zero)
  simpa using su 1

theorem Cuts.lift [B.Normal] {𝔭 : Ideal A'} [𝔭.IsPrime] {χ : G → A'} (H : Lives u m T 𝔭.ResidueField → Cuts 𝔭.ResidueField W B 𝓧 χ)
    (h : W.SplitOn B N Q T) (k : Kill W T m 𝓧) (le : N ≤ B) (hχ : ∀ g ∈ B, χ g = 1) (hT : ∀ t ∈ T, algebraMap A A' t ∉ 𝔭)
    (hC : ∀ t ∉ 𝔭, IsUnit (algebraMap A' C t)) (hE : Lives u m T E) (hη : ∀ g, IsNilpotent (η g - algebraMap A' C (χ g))) :
    Cuts E W N 𝓧 η := by
  refine cuts_of_max h k (fun t ht => IsScalarTower.algebraMap_apply A A' C t ▸ hC _ (hT t ht)) hE fun I mx hI => ?_
  let f : Localization.AtPrime 𝔭 →ₐ[A'] C ⧸ I := IsLocalization.liftAlgHom (M := 𝔭.primeCompl) (f := Algebra.ofId _ _)
    fun t => (hC t t.2).map (Ideal.Quotient.mk I)
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower A' (Localization.AtPrime 𝔭) (C ⧸ I) := .of_algHom f
  have : IsScalarTower A (Localization.AtPrime 𝔭) (C ⧸ I) := .of_algHom (f.restrictScalars A)
  have e (g) (v : P ⊕ P → G → C ⧸ I) : η g • v = χ g • v := by
    rw [← algebraMap_smul (C ⧸ I), ← algebraMap_smul (C ⧸ I) (χ g)]
    exact congrArg (· • v) (Ideal.Quotient.eq.2 (nilradical_le_prime I (hη g)))
  have := cuts_of_max (η := fun g => algebraMap A' (Localization.AtPrime 𝔭) (χ g)) h k
    (fun t ht => IsLocalization.map_units (M := 𝔭.primeCompl) _ ⟨_, hT t ht⟩) hI fun J mx hJ => by
      obtain rfl := IsLocalRing.eq_maximalIdeal mx
      simp only [Cuts, algebraMap_smul]
      exact (H hJ).up h k hJ le hχ
  simpa only [Cuts, algebraMap_smul, e] using this

end ArtinSoluble.L.Rep.Free
