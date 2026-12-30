import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Kernels.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.HeckeKernels.CapProduct
noncomputable section
open Matrix Filter Topology NumberField
namespace ArtinSoluble.L.Multivectors.HeckeKernels
open Op hiding Level
open Op.AdelicRules
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK finitePlaceInclusion₂ cpt)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} {S : Set (RamanujanSelberg.Pl K)} {f : Subgroup (FiniteAdelicGeneralLinear₂ K N) → Chain K N}
  {B : Base p} {𝔰 : Fam.Source B} [Algebra B.F₀ K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)]
  {X : Frame 𝔰.Q K 𝒦} {𝒱 : Loc.Weight N} {U U' : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {hU' : IsNeat U'} {ϰ : U →* ℂ_[p]ˣ} {ϰ' : U' →* ℂ_[p]ˣ}
  {Λ : ∀ v, Line (𝒦 v) N} {k : Kern K 𝒦 𝒱} {v : P} {s : Bool} {η : AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d)} {c : ℕ}

variable (X v) in
def cp : FiniteAdelicGeneralLinear₂ K N →* GL (Fin N) (𝒦 v) := GeneralLinearGroup.map (X.π v)

theorem cp_eq_map_cpt (a : FiniteAdelicGeneralLinear₂ K N) : cp X v a = (cpt (X.pl v) a).map (X.iso v).toRingHom := Units.ext (Matrix.ext fun _ _ => X.π_eq v _)
theorem atP_eq (g : GL (Fin N) _) : atP X v g = finitePlaceInclusion₂ (X.pl v) (g.map (X.iso v).symm.toRingHom) := rfl
@[simp] theorem cp_atP_eq_self (g : GL (Fin N) _) : cp X v (atP X v g) = g := by
  rw [cp_eq_map_cpt, atP_eq, component_localEmbedding₃]; exact Units.ext (Matrix.ext fun _ _ => (X.iso v).apply_symm_apply _)
theorem atPlace_component_eq_part (a : FiniteAdelicGeneralLinear₂ K N) : atP X v (cp X v a) = part {X.pl v} a := by
  rw [cp_eq_map_cpt, atP_eq, ← localEmbedding_cpt_eq_part]; exact congrArg _ (Units.ext (Matrix.ext fun _ _ => (X.iso v).symm_apply_apply _))
theorem not_tame : X.pl v ∉ tame p K := X.range_place.le ⟨v, rfl⟩

theorem mul_atP_comm_of_cpt_eq_one {a : FiniteAdelicGeneralLinear₂ K N} (h : cpt (X.pl v) a = 1) (g) : a * atP X v g = atP X v g * a := cpt_ext fun w => by
  rw [MonoidHom.map_mul, MonoidHom.map_mul]
  obtain rfl | n := eq_or_ne w (X.pl v)
  · rw [h, one_mul, mul_one]
  · rw [atP_eq, cpt_jF_of_ne n, one_mul, mul_one]

variable (X 𝒱) in
def km (s : Bool) (g : FiniteAdelicGeneralLinear₂ K N) : Module.End ℂ_[p] (Kern K 𝒦 𝒱) :=
  ⟨⟨kernelTranslate X s g, fun _ _ => funext₃ fun _ _ _ => by cases s; exacts [Matrix.mul_add _ _ _, Matrix.add_mul _ _ _]⟩,
    fun _ _ => funext₃ fun _ _ _ => by cases s <;> simp only [kernelTranslate, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]⟩
theorem km_eq_kernelTranslate (g) : km X 𝒱 s g k = kernelTranslate X s g k := rfl
theorem km_km_eq_km_onSide (g y) : km X 𝒱 s g (km X 𝒱 s y k) = km X 𝒱 s (onSide s y g) k := by
  cases s <;> simp only [km_eq_kernelTranslate, kernelTranslate, onSide, MonoidHom.map_mul, _root_.mul_inv_rev, mul_assoc]
theorem km_atP_km_atP (g y) : km X 𝒱 s (atP X v g) (km X 𝒱 s (atP X v y) k) = km X 𝒱 s (atP X v (onSide s y g)) k := by
  cases s <;> simp only [km_km_eq_km_onSide, onSide, MonoidHom.map_mul]
theorem km_comm_of_commute {t g y} (h : s = t → g * y = y * g) : km X 𝒱 s g (km X 𝒱 t y k) = km X 𝒱 t y (km X 𝒱 s g k) := by
  cases s <;> cases t
  on_goal 4 => simp only [km_km_eq_km_onSide, onSide, h rfl]
  · simp only [km_km_eq_km_onSide, onSide, h rfl]
  all_goals simp only [km_eq_kernelTranslate, kernelTranslate, mul_assoc]

theorem orb_sum {w : RamanujanSelberg.Pl K} {M : Type} [AddCommMonoid M] (y : GL (Fin N) (w.adicCompletion K)) (F : _ → M) :
    ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO w N) (y : _ ⧸ RamanujanSelberg.KO w N), F h = ∑ h ∈ StandardTests.orb y, F h := finsum_mem_eq_finite_toFinset_sum _ (StandardTests.finite_orb y)

variable (X 𝒱 ϰ S) in
def zetaKernels : Submodule ℂ_[p] (Kern K 𝒦 𝒱) where
  carrier := {k | IsZeta X ϰ S k}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, (coboundaryEnd ℂ_[p]).map_zero, fun s u _ => (km X 𝒱 s u).map_zero.trans (smul_zero _).symm, by simp⟩
  add_mem' a b := ⟨fun t h => by simp [a.deg t h, b.deg t h], fun t h => by simp [a.rel t h, b.rel t h], fun _ _ _ _ => by simp only [Pi.add_apply, a.left, b.left],
    (coboundaryEnd ℂ_[p]).ker.add_mem a.closed b.closed, fun s u h => by rw [← km_eq_kernelTranslate, LinearMap.map_add, km_eq_kernelTranslate, km_eq_kernelTranslate, a.right s u h, b.right s u h, smul_add],
    fun w h y t x x' => by simpa only [orb_sum, Pi.add_apply, Finset.sum_add_distrib] using congrArg₂ (· + ·) (a.sph w h y t x x') (b.sph w h y t x x')⟩
  smul_mem' r _ a := ⟨fun t h => by simp [a.deg t h], fun t h => by simp [a.rel t h], fun _ _ _ _ => by simp only [Pi.smul_apply, a.left],
    (coboundaryEnd ℂ_[p]).ker.smul_mem r a.closed, fun s u h => by rw [← km_eq_kernelTranslate, LinearMap.map_smul, km_eq_kernelTranslate, a.right s u h, smul_comm],
    fun w h y t x x' => by simpa only [orb_sum, Pi.smul_apply, Finset.smul_sum] using congrArg (r • ·) (a.sph w h y t x x')⟩

theorem isZeta_km (h : IsZeta X ϰ S k) (s g) : IsZeta X ϰ S (km X 𝒱 s (atP X v g) k) := by
  obtain ⟨l, e⟩ : ∃ l : _ →+ _, km X 𝒱 s (atP X v g) k = fun t => l (k t) :=
    ⟨(Pi.evalAddMonoidHom _ []).comp ((km X 𝒱 s (atP X v g)).toAddMonoidHom.comp (Pi.constAddMonoidHom _ _)), by cases s <;> rfl⟩
  refine ⟨fun t n => by simp [e, h.deg t n], fun t n => by simp [e, h.rel t n], fun _ _ _ _ => by cases s <;> simp only [km_eq_kernelTranslate, kernelTranslate, mul_assoc, h.left],
    funext fun t => by rw [e, ← Z.K.map_cob, h.closed]; exact l.map_zero, fun t u hu => ?_, fun w hw y t a a' => ?_⟩
  · rw [← km_eq_kernelTranslate, km_comm_of_commute fun _ => mul_atP_comm_of_cpt_eq_one (by rw [← hu, cpt_part, if_neg not_tame]) g, km_eq_kernelTranslate u.1, h.right t u hu, LinearMap.map_smul]
  have c (a : FiniteAdelicGeneralLinear₂ K N) y : a * finitePlaceInclusion₂ w y * atP X v g = a * atP X v g * finitePlaceInclusion₂ w y ∧ a * finitePlaceInclusion₂ w y * (atP X v g)⁻¹ = a * (atP X v g)⁻¹ * finitePlaceInclusion₂ w y := by
    simp only [mul_assoc, ← MonoidHom.map_inv, mul_atP_comm_of_cpt_eq_one (cpt_jF_of_ne (ne_of_mem_of_not_mem hw.1 (not_tame (X := X) (v := v))).symm y), and_self]
  have := h.sph w hw y t
  simp only [orb_sum] at this ⊢
  cases s <;> simp only [km_eq_kernelTranslate, kernelTranslate, ← Finset.mul_sum, ← Finset.sum_mul, c, this]

theorem isKer {U₀ : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {ϰ₀ : U₀ →* ℂ_[p]ˣ} (h : IsZeta X ϰ₀ S k) (e : ∀ u : U, km X 𝒱 true u k = (ϰ u).1 • k)
    (e' : ∀ u : U', km X 𝒱 false u k = (ϰ' u).1 • k) : IsKer (X.level 𝒱 hU ϰ) (X.level 𝒱 hU' ϰ') (top K N) k := by
  refine ⟨h.deg, h.rel, h.left, fun (u : U) (u' : U') t a a' => ?_⟩
  have e := congrArg (· t a a' * X.rep 𝒱 u) (e u)
  have e' := congrArg (X.rep 𝒱 u' * · t (a * u) (a' * u')) (e' u')
  simp only [km_eq_kernelTranslate, kernelTranslate, mul_assoc, ← MonoidHom.map_mul, inv_mul_cancel, MonoidHom.map_one, mul_one] at e
  simp only [km_eq_kernelTranslate, kernelTranslate, ← mul_assoc, ← MonoidHom.map_mul, mul_inv_cancel, MonoidHom.map_one, one_mul, mul_inv_cancel_right] at e'
  show (ϰ' u').1 • X.rep 𝒱 u' * k t (a * u) (a' * u') = _ * (ϰ u).1 • X.rep 𝒱 u
  simpa only [Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul] using e'.symm.trans e

variable (fit : Fits X 𝒱 hU ϰ S Λ)
include fit

theorem cp_mem_J (u : U) : cp X v u.1 ∈ (Λ v).J := (fit.mem u).1 (fit.std.prod _ _ u.2) v

theorem eigen (h : IsZeta X ϰ S k) (u : U) (line : ∀ w (g : (Λ w).J), g = cp X w u.1 → km X 𝒱 s (atP X w g) k = ((Λ w).ϰ g).1 • k) :
    km X 𝒱 s u k = (ϰ u).1 • k := by
  obtain ⟨a, e, h⟩ : ∃ a : U, a.1 = part (X.pl '' (.univ : Finset P) ∪ tame p K) u.1 ∧ km X 𝒱 s a k = (ϰ a).1 • k := by
    induction (.univ : Finset P) using Finset.induction with
    | empty => exact ⟨⟨_, fit.std.prod _ _ u.2⟩, rfl, h.right s _ (by simp [part_part])⟩
    | insert w T n ih =>
      obtain ⟨a, e, h⟩ := ih
      obtain ⟨b, e', h'⟩ := fit.neb w ⟨_, cp_mem_J fit u⟩
      have l := line w ⟨_, cp_mem_J fit u⟩ rfl
      rw [← e', ← h'] at l
      refine ⟨b * a, ?_, ?_⟩
      · rw [Subgroup.coe_mul, e, e', atPlace_component_eq_part, ← part_union (by simp [n, not_tame]), Finset.coe_insert, Set.image_insert_eq, Set.insert_union, Set.singleton_union]
      cases s
      · exact (km_km_eq_km_onSide a.1 b.1).symm.trans (by simp [h, l, smul_smul])
      · exact (km_km_eq_km_onSide b.1 a.1).symm.trans (by simp [h, l, smul_smul, mul_comm])
  rwa [show a = u from Subtype.ext (by simpa [X.range_place] using e)] at h

theorem exists_conj (u : U) (g) (a : ∃ j, (Λ v).ϰ j = 1 ∧ j.1 = cp X v u.1) (b : ∃ j, (Λ v).ϰ j = 1 ∧ j.1 = g * cp X v u.1 * g⁻¹) :
    ∃ u' : U, u'.1 = atP X v g * u * (atP X v g)⁻¹ ∧ ϰ u' = ϰ u := by
  choose l e n using fit.neb v
  obtain ⟨a, a1, ha⟩ := a
  obtain ⟨b, b1, hb⟩ := b
  refine ⟨l b * ((l a)⁻¹ * u), ?_, by simp [n, a1, b1]⟩
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, e, ha, hb]
  rw [MonoidHom.map_mul, mul_assoc, ← mul_atP_comm_of_cpt_eq_one _ g⁻¹]
  · simp [mul_assoc]
  · simp [atPlace_component_eq_part]

theorem exists_deep (H : OpenSubgroup (GL (Fin N) (𝒦 v))) : ∃ (U' : _) (hU' : IsNeat U') (ϰ' : U' →* ℂ_[p]ˣ), (X.level 𝒱 hU' ϰ').IsStd p S ϰ' ∧
    (∀ a, a ∈ U' ↔ a ∈ U ∧ cp X v a ∈ H) ∧ ∀ u' : U', ∃ u : U, u.1 = u' ∧ ϰ u = ϰ' u' ∧ cp X v u.1 ∈ H := by
  have c : Continuous (cp (N := N) X v) := Continuous.units_map _ (continuous_id.matrix_map (X.cont v))
  have one {T} (n : X.pl v ∉ T) (a : FiniteAdelicGeneralLinear₂ K N) : cp X v (part T a) ∈ H := by simp [cp_eq_map_cpt, n]
  refine ⟨U ⊓ H.1.comap (cp X v), ⟨hU.isOpen.inter (H.isOpen.preimage c), hU.compact.inter_right (H.isClosed.preimage c), fun γ a h => hU.free γ a h.1⟩,
    ϰ.comp (Subgroup.inclusion inf_le_left), ⟨fun u h => fit.std.le u h.1, fun T u h => ⟨fit.std.prod T u h.1, ?_⟩, fun a h => ?_,
      fit.std.smooth.comp_continuous (continuous_subtype_val.subtype_mk fun u => u.2.1), fun u => fit.std.σ_eq ⟨u, u.2.1⟩⟩, fun _ => .rfl, fun u => ⟨⟨u, u.2.1⟩, rfl, rfl, u.2.2⟩⟩
  · refine (em (X.pl v ∈ T)).elim (fun m => show cp X v _ ∈ H from ?_) (one · u)
    rw [cp_eq_map_cpt, cpt_part, if_pos m, ← cp_eq_map_cpt]; exact h.2
  · obtain ⟨u, e⟩ := fit.std.full a h
    exact ⟨⟨u, u.2, e.1 ▸ one (not_tame ·.1) a⟩, e⟩

end ArtinSoluble.L.Multivectors.HeckeKernels
