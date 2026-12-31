import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentDimension
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies.Disc
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime]

namespace ComponentBaseChange
variable {E E₁ : PField p} [Algebra (IntegerSubring₂ E) (IntegerSubring₂ E₁)]
  (hu : ∀ a : IntegerSubring₂ E, ((algebraMap (IntegerSubring₂ E) (IntegerSubring₂ E₁) a : IntegerSubring₂ E₁) : PadicAlgCl p) = (a : PadicAlgCl p))
variable (X : Dom E)

def incl : IntegerSubring₂ E₁ →ₐ[IntegerSubring₂ E] PadicAlgCl p where
  toRingHom := (IntegerSubring₂ E₁).subtype
  commutes' a := hu a

def psi : X ⊗[IntegerSubring₂ E] IntegerSubring₂ E₁ →ₐ[IntegerSubring₂ E] PadicAlgCl p ⊗[IntegerSubring₂ E] X :=
  Algebra.TensorProduct.productMap Algebra.TensorProduct.includeRight
    ((Algebra.TensorProduct.includeLeft (S := IntegerSubring₂ E)).comp (incl hu))

def ev (x : X.Pt) : X ⊗[IntegerSubring₂ E] IntegerSubring₂ E₁ →+* PadicAlgCl p := (bar x).toRingHom.comp (psi hu X).toRingHom

theorem ev_tmul (x : X.Pt) (a : X) (o : IntegerSubring₂ E₁) : ev hu X x (a ⊗ₜ o) = x.f a * (o : PadicAlgCl p) := by
  simp [ev, psi, bar, ptAlg, incl, Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.lift_tmul]
  exact mul_comm _ _

def Phi : X ⊗[IntegerSubring₂ E] IntegerSubring₂ E₁ →+* (X.Pt → PadicAlgCl p) := RingHom.pi (ev hu X)

def K : Ideal (X ⊗[IntegerSubring₂ E] IntegerSubring₂ E₁) := RingHom.ker (Phi hu X)

theorem mem_K {z : X ⊗[IntegerSubring₂ E] IntegerSubring₂ E₁} : z ∈ K hu X ↔ ∀ x, ev hu X x z = 0 := by
  simp only [K, RingHom.mem_ker, Phi]; exact funext_iff

theorem nonempty : Nonempty X.Pt := by
  by_contra h
  have := X.dense 1 fun b _ => (h ⟨b⟩).elim
  exact one_ne_zero this

theorem K_prime (h : GeomIrr X) : (K hu X).IsPrime := by
  refine ⟨fun e => ?_, fun {z w} m => ?_⟩
  · obtain ⟨x⟩ := nonempty X
    have := (mem_K hu X).1 (e ▸ Submodule.mem_top : (1 : X ⊗[IntegerSubring₂ E] IntegerSubring₂ E₁) ∈ K hu X) x
    simp at this
  · rw [mem_K] at m
    simp only [mem_K]
    exact h (psi hu X z) (psi hu X w) fun x => by simpa [ev] using m x

def T : Type := X ⊗[IntegerSubring₂ E] IntegerSubring₂ E₁ ⧸ K hu X
instance : CommRing (T hu X) := Ideal.Quotient.commRing _
instance : Algebra X (T hu X) := Ideal.Quotient.algebra _
def mk : X ⊗[IntegerSubring₂ E] IntegerSubring₂ E₁ →ₐ[X] T hu X := Ideal.Quotient.mkₐ X (K hu X)
instance : Algebra (IntegerSubring₂ E₁) (T hu X) :=
  ((mk hu X).toRingHom.comp (Algebra.TensorProduct.includeRight (R := IntegerSubring₂ E) (A := X)).toRingHom).toAlgebra

theorem mk_surjective : Function.Surjective (mk hu X) := Ideal.Quotient.mkₐ_surjective _ _

theorem algebraMap_X (a : X) : algebraMap X (T hu X) a = mk hu X (a ⊗ₜ 1) := rfl
theorem algebraMap_O (o : IntegerSubring₂ E₁) : algebraMap (IntegerSubring₂ E₁) (T hu X) o = mk hu X (1 ⊗ₜ o) := rfl

theorem mk_tmul (a : X) (o : IntegerSubring₂ E₁) :
    mk hu X (a ⊗ₜ o) = algebraMap X (T hu X) a * algebraMap (IntegerSubring₂ E₁) (T hu X) o := by
  rw [algebraMap_X, algebraMap_O, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem algebraMap_X_E (r : IntegerSubring₂ E) : algebraMap X (T hu X) (algebraMap (IntegerSubring₂ E) X r) =
    algebraMap (IntegerSubring₂ E₁) (T hu X) (algebraMap (IntegerSubring₂ E) (IntegerSubring₂ E₁) r) := by
  rw [algebraMap_X, algebraMap_O, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    TensorProduct.smul_tmul]

theorem injective : Function.Injective (algebraMap X (T hu X)) := by
  refine (injective_iff_map_eq_zero _).2 fun a z => X.dense a fun x _ => ?_
  have := (mem_K hu X).1 (Ideal.Quotient.eq_zero_iff_mem.1 z) x
  simpa [ev_tmul] using this

variable [Module.Finite (IntegerSubring₂ E) (IntegerSubring₂ E₁)]

theorem finite : (algebraMap X (T hu X)).Finite :=
  RingHom.finite_algebraMap.2 (inferInstanceAs (Module.Finite X (X ⊗[IntegerSubring₂ E] IntegerSubring₂ E₁ ⧸ K hu X)))

theorem dom (h : GeomIrr X) : IsDomain (T hu X) := haveI := K_prime hu X h; Ideal.Quotient.isDomain _

theorem isCompleteNoetherianLocal_of_geomIrr (h : GeomIrr X) : CA.IsCNL (T hu X) := haveI := dom hu X h; CA.isCNL_of_finite_of_isDomain _ (finite hu X)

theorem loc (h : GeomIrr X) : IsLocalHom (algebraMap X (T hu X)) :=
  haveI := isCompleteNoetherianLocal_of_geomIrr hu X h; (finite hu X).to_isIntegral.isLocalHom (injective hu X)

theorem locO (h : GeomIrr X) [FiniteDimensional ℚ_[p] E₁] : IsLocalHom (algebraMap (IntegerSubring₂ E₁) (T hu X)) := by
  haveI := isCompleteNoetherianLocal_of_geomIrr hu X h; haveI := loc hu X h
  have ker {Ω : Type} [Field Ω] (g : IntegerSubring₂ E₁ →+* Ω) (z : (p : Ω) = 0) : maximalIdeal _ ≤ RingHom.ker g :=
    (eq_maximalIdeal ((RingHom.ker_isPrime g).isMaximal ((Submodule.ne_bot_iff _).2 ⟨p, by simpa, NeZero.ne _⟩))).ge
  exact ⟨fun a => not_imp_not.1 fun m => (residue_eq_zero_iff (algebraMap (IntegerSubring₂ E₁) (T hu X) a)).1 <|
    ker ((residue (T hu X)).comp (algebraMap (IntegerSubring₂ E₁) (T hu X))) (by
      simpa only [map_natCast] using (residue_eq_zero_iff _).2 (map_nonunit (algebraMap X (T hu X)) p X.p_nonunit)) m⟩

abbrev X1 (h : GeomIrr X) [FiniteDimensional ℚ_[p] E₁] : Dom E₁ :=
  haveI := dom hu X h; haveI := isCompleteNoetherianLocal_of_geomIrr hu X h; haveI := loc hu X h; haveI := locO hu X h
  haveI := DomainFamilyAlgebra.finite_res (algebraMap X (T hu X)) (finite hu X)
  haveI := (RingHom.charZero_iff (injective hu X)).1 inferInstance
  ⟨T hu X⟩


section comp
variable {E E₁ : PField p} [Algebra (IntegerSubring₂ E) (IntegerSubring₂ E₁)]
  (hu : ∀ a : IntegerSubring₂ E, ((algebraMap (IntegerSubring₂ E) (IntegerSubring₂ E₁) a : IntegerSubring₂ E₁) : PadicAlgCl p) = (a : PadicAlgCl p))
  (X : Dom E) [Module.Finite (IntegerSubring₂ E) (IntegerSubring₂ E₁)] (h : GeomIrr X) [FiniteDimensional ℚ_[p] E₁]

def res (t : (X1 hu X h).Pt) : X.Pt :=
  X.ptOf ⟨t.f.comp (algebraMap X (T hu X)), fun r => by
    change t.f (algebraMap X (T hu X) (algebraMap (IntegerSubring₂ E) X r)) = _
    rw [algebraMap_X_E]; exact (t.lin _).trans (hu r)⟩

theorem res_f (t : (X1 hu X h).Pt) (a : X) : (res hu X h t).f a = t.f (algebraMap X (T hu X) a) := rfl

def ext (x : X.Pt) : (X1 hu X h).Pt :=
  (X1 hu X h).ptOf ⟨Ideal.Quotient.lift (K hu X) (ev hu X x) (fun z hz => (mem_K hu X).1 hz x), fun o => by
    change ev hu X x (1 ⊗ₜ o) = _
    rw [ev_tmul, map_one, one_mul]; rfl⟩

theorem res_ext (x : X.Pt) : res hu X h (ext hu X h x) = x :=
  Dom.Pt.ext (RingHom.ext fun a => by
    change ev hu X x (a ⊗ₜ 1) = x.f a
    rw [ev_tmul]; simp)

theorem key (t : (X1 hu X h).Pt) (z : X ⊗[IntegerSubring₂ E] IntegerSubring₂ E₁) : t.f (mk hu X z) = ev hu X (res hu X h t) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a o =>
    rw [mk_tmul, ev_tmul, res_f]
    erw [map_mul, t.lin o]
  | add z w hz hw => rw [map_add, map_add, hz, hw, map_add]

variable {𝒦 : PField p} {n : ℕ}

def baseChangedLift (ρ : 𝒦.fixingSubgroup → Mat n X) : 𝒦.fixingSubgroup → Mat n (X1 hu X h) :=
  fun s => (ρ s).map (algebraMap X (T hu X))

theorem pt_baseChangedLift (ρ : 𝒦.fixingSubgroup → Mat n X) (t : (X1 hu X h).Pt) :
    pt (baseChangedLift hu X h ρ) t = pt ρ (res hu X h t) := rfl

theorem bar_lift (c : PadicAlgCl p ⊗[IntegerSubring₂ E₁] (X1 hu X h)) :
    ∃ c' : PadicAlgCl p ⊗[IntegerSubring₂ E] X, ∀ t, bar t c = bar (res hu X h t) c' := by
  induction c using TensorProduct.induction_on with
  | zero => exact ⟨0, fun t => by simp⟩
  | tmul l τ =>
    obtain ⟨z, rfl⟩ := mk_surjective hu X τ
    refine ⟨l • psi hu X z, fun t => ?_⟩
    rw [map_smul, bar, Algebra.TensorProduct.lift_tmul]
    change l * t.f (mk hu X z) = l • ev hu X (res hu X h t) z
    rw [key, smul_eq_mul]
  | add c d hc hd =>
    obtain ⟨c', hc⟩ := hc
    obtain ⟨d', hd⟩ := hd
    exact ⟨c' + d', fun t => by rw [map_add, map_add, hc, hd]⟩

theorem geo : GeomIrr (X1 hu X h) := fun c d hcd => by
  obtain ⟨c', hc⟩ := bar_lift hu X h c
  obtain ⟨d', hd⟩ := bar_lift hu X h d
  have := h c' d' fun x => by rw [← res_ext hu X h x, ← hc, ← hd]; exact hcd _
  exact this.imp (fun e t => (hc t).trans (e _)) (fun e t => (hd t).trans (e _))

theorem gen_aux (ρ : 𝒦.fixingSubgroup → Mat n X) {a : X}
    (ha : a ∈ Algebra.adjoin (IntegerSubring₂ E) {c : X | ∃ s i j, c = ρ s i j}) :
    algebraMap X (T hu X) a ∈ Algebra.adjoin (IntegerSubring₂ E₁) {c : X1 hu X h | ∃ s i j, c = baseChangedLift hu X h ρ s i j} := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨s, i, j, rfl⟩ := hy
    exact Algebra.subset_adjoin ⟨s, i, j, rfl⟩
  | algebraMap r =>
    rw [algebraMap_X_E]; exact Subalgebra.algebraMap_mem _ _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz

theorem map_pow_mem {a : X} {k : ℕ} (ha : a ∈ maximalIdeal X ^ k) :
    haveI := isCompleteNoetherianLocal_of_geomIrr hu X h; algebraMap X (T hu X) a ∈ maximalIdeal (X1 hu X h) ^ k := by
  have := isCompleteNoetherianLocal_of_geomIrr hu X h
  have := loc hu X h
  have le : maximalIdeal X ≤ (maximalIdeal (X1 hu X h)).comap (algebraMap X (T hu X)) := fun y hy =>
    map_nonunit (algebraMap X (T hu X)) y hy
  exact Ideal.le_comap_pow _ k (Ideal.pow_right_mono le k ha)

theorem gen (ρ : 𝒦.fixingSubgroup → Mat n X) (hg : ∀ (a : X) (k : ℕ), ∃ q ∈ Algebra.adjoin (IntegerSubring₂ E)
      {c : X | ∃ s i j, c = ρ s i j}, a - q ∈ maximalIdeal X ^ k) :
    haveI := isCompleteNoetherianLocal_of_geomIrr hu X h; ∀ (a : X1 hu X h) (k : ℕ), ∃ q ∈ Algebra.adjoin (IntegerSubring₂ E₁) {c : X1 hu X h | ∃ s i j, c = baseChangedLift hu X h ρ s i j},
      a - q ∈ maximalIdeal (X1 hu X h) ^ k := by
  have := isCompleteNoetherianLocal_of_geomIrr hu X h
  intro a k
  obtain ⟨z, rfl⟩ := mk_surjective hu X a
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | tmul a o =>
    obtain ⟨q, hq, hm⟩ := hg a k
    refine ⟨algebraMap X (T hu X) q * algebraMap (IntegerSubring₂ E₁) (T hu X) o,
      mul_mem (gen_aux hu X h ρ hq) (Subalgebra.algebraMap_mem _ _), ?_⟩
    rw [mk_tmul, ← sub_mul, ← map_sub]
    exact Ideal.mul_mem_right _ _ (map_pow_mem hu X h hm)
  | add z w hz hw =>
    obtain ⟨q, hq, hm⟩ := hz
    obtain ⟨q', hq', hm'⟩ := hw
    refine ⟨q + q', add_mem hq hq', ?_⟩
    rw [map_add, add_sub_add_comm]; exact add_mem hm hm'

end comp
end ComponentBaseChange

theorem componentDimension_baseChange : ST.componentBaseChangeDimension (p := p) := by
  unfold ST.componentBaseChangeDimension
  intro 𝒦 _ n m E X ρ hX E₁ hle hfd
  have := X.fd
  let u : IntegerSubring₂ E →+* IntegerSubring₂ E₁ := Subring.inclusion fun _ h => ⟨hle h.1, h.2⟩
  letI : Algebra (IntegerSubring₂ E) (IntegerSubring₂ E₁) := u.toAlgebra
  have hu : ∀ a : IntegerSubring₂ E, ((algebraMap (IntegerSubring₂ E) (IntegerSubring₂ E₁) a : IntegerSubring₂ E₁) : PadicAlgCl p) = a := fun _ => rfl
  have : Module.Finite (IntegerSubring₂ E) (IntegerSubring₂ E₁) := RingHom.Finite.of_comp_finite (f := DomainFamilyAlgebra.zp E) (g := u) (DomainFamilyAlgebra.finite_padicInt_integers E₁)
  have hg := hX.geo
  have := ComponentBaseChange.isCompleteNoetherianLocal_of_geomIrr hu X hg
  refine ⟨ComponentBaseChange.X1 hu X hg, ComponentBaseChange.baseChangedLift hu X hg ρ, ⟨?_, fun t => ?_, ComponentBaseChange.geo hu X hg,
    ComponentBaseChange.gen hu X hg ρ hX.gen, ?_⟩, ?_⟩
  · exact IsLift.map hX.lift (algebraMap X (ComponentBaseChange.T hu X)) (ComponentBaseChange.loc hu X hg)
  · rw [ComponentBaseChange.pt_baseChangedLift]; exact hX.crys _
  · intro E' hE' B ρ' hl hc ⟨b, t, e⟩ b'
    obtain ⟨x, hx⟩ := hX.max E' (le_trans hle hE') B ρ' hl hc ⟨b, ComponentBaseChange.res hu X hg t, e.trans (ComponentBaseChange.pt_baseChangedLift hu X hg ρ t)⟩ b'
    exact ⟨ComponentBaseChange.ext hu X hg x, hx.trans (by rw [ComponentBaseChange.pt_baseChangedLift, ComponentBaseChange.res_ext])⟩
  · exact CA.ringKrullDim_le_of_isIntegral _ (ComponentBaseChange.finite hu X).to_isIntegral

end ArtinAllFieldsProofs.CrystallinePath
