import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.AdaptedLiftMap.Cohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.ErrorTerm
open Filter Topology
open scoped Matrix
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.CrystallineNaturality
open Blk
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {L L' : Lift p A ν} (h : L.Adapted S) {χ : S.X} (g : χ ∈ S.gen)

variable (S) in
def atV : S.V A →ₗ[A] S.H S.v → ν → A := ⟨⟨fun w g i => w (S.v, i) g, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem atV_apply (w : S.V A) (g i) : atV S w g i = w (S.v, i) g := rfl

theorem at_v {w : S.V A} (hw : ∀ b, w b ∈ S.Z b χ) (j : ν) :
    (w (S.v, j) : S.H S.v → A) ∈ coc (S.base S.v) fun g => (χ (S.π S.v g) : C) • (S.ψ (S.v, j) g : A) := hw (S.v, j)

def mu (j : ν) : H (S.gal (S.v, j) χ) →ₗ[A] Coh (wU h (S.π S.v) χ) := (good g).mu h j

theorem mem_cocycles_rU_iff {c : S.H S.v → ν → A} : c ∈ cocycles (rU h (S.π S.v) χ) ↔
    ∀ i, Continuous (c · i) ∧ ∀ g k : S.H S.v, c (g * k) i = c g i + (χ (S.π S.v g) : C) • ∑ j, L.U g i j * c k j := by
  refine (and_congr continuous_pi_iff ?_).trans forall_and.symm
  simp only [localTwistRep_apply, Matrix.smul_mulVec, funext_iff]
  exact ⟨fun h i g k => h g k i, fun h g k i => h i g k⟩

theorem map_eq_of_mem {B : Type} [NormedCommRing B] [Algebra (Unr p) B] [Coef p B] {f : A →+* B} (hf : IsHom p f) {I : Ideal A}
    (z : ∀ a ∈ I, f a = 0) {x y} (m : x - y ∈ I.map (algebraMap A (Per p A))) : Per.map hf x = Per.map hf y :=
  (RingHom.sub_mem_ker_iff _).1 (Ideal.map_le_iff_le_comap.2 (fun a m => by simp [z a m]) m)

variable (S) in
include S in
theorem exists_quot {I : Ideal A} (ne : I ≠ ⊤) : ∃ (B : Type) (_ : NormedCommRing B) (_ : Algebra (Unr p) B) (_ : Coef p B) (f : A →+* B),
    IsHom p f ∧ ∀ a, f a = 0 ↔ a ∈ I := by
  have : IsClosed (I : Set A) :=
    letI : NontriviallyNormedField C := .ofNormNeOne ⟨p, norm_pos_iff.1 (Pow.norm_p p C ▸ Pow.inv_p_pos p), Pow.norm_p p C ▸ (Pow.inv_p_lt p).ne⟩
    (I.restrictScalars C).closed_of_finiteDimensional
  obtain ⟨B, _, _, _, _, f, le, lt, z⟩ : ∃ (B : Type) (_ : NormedCommRing B) (_ : NormedAlgebra (PadicAlgCl p) B) (_ : CompleteSpace B) (_ : Nontrivial B)
      (f : A →ₐ[PadicAlgCl p] B), (∀ a, ‖f a‖ ≤ ‖a‖) ∧ (∀ x {ε}, 0 < ε → ∃ a, f a = x ∧ ‖a‖ < ‖x‖ + ε) ∧ ∀ a, f a = 0 ↔ a ∈ I :=
    ⟨A ⧸ I, inferInstance, inferInstance, inferInstance, Ideal.Quotient.nontrivial_iff.2 ne, Ideal.Quotient.mkₐ _ I, Ideal.Quotient.norm_mk_le I,
      fun x _ => Ideal.Quotient.norm_mk_lt x, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
  have : NormOneClass B := ⟨le_antisymm (by simpa using le 1) (one_le_norm_one B)⟩
  have : IsUltrametricDist B := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => le_of_forall_pos_le_add fun ε e => by
    obtain ⟨⟨a, rfl, u⟩, b, rfl, v⟩ := And.intro (lt x e) (lt y e)
    rw [← map_add, ← max_add_add_right]
    exact (le _).trans ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max u.le v.le))
  exact ⟨B, inferInstance, inferInstance, inferInstance, f, ⟨AddMonoidHomClass.continuous_of_bound f 1 (by simpa), fun a => f.commutes a.1⟩, z⟩

variable (C) in
theorem exists_small {I : Ideal A} (ne : I ≠ ⊥) : ∃ (μ : A →ₗ[C] C) (ϑ : A), ϑ ∈ I ∧ μ ϑ = 1 ∧ ∀ x ∈ I, ∀ a, μ (a * x) = IsJet.r (C := C) a * μ x := by
  have := IsNoetherianRing.of_finite C A
  obtain ⟨J, n, mul⟩ : ∃ J : Ideal A, ¬ I ≤ J ∧ ∀ a, IsJet.r (C := C) a = 0 → ∀ x ∈ I, a * x ∈ J := ⟨Ideal.jacobson ⊥ * I,
    fun le => ne (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.jacobson ⊥) I (IsNoetherian.noetherian I) le le_rfl),
    fun a z x => Ideal.mul_mem_mul (Ideal.radical_le_jacobson (I := ⊥) (mem_nilradical.2 (IsJet.nil (C := C) a z)))⟩
  obtain ⟨ϑ, m, n⟩ := SetLike.not_le_iff_exists.1 n
  obtain ⟨μ, z, e⟩ := LinearMap.exists_extend_of_notMem (v := ϑ) (0 : J.restrictScalars C →ₗ[C] C) n 1
  refine ⟨μ, ϑ, m, e, fun x m a => ?_⟩
  have : μ ((a - algebraMap C A (IsJet.r a)) * x) = 0 := LinearMap.congr_fun z ⟨_, mul (a - algebraMap C A (IsJet.r a)) (by simp) x m⟩
  rwa [sub_mul, map_sub, ← Algebra.smul_def, map_smul, sub_eq_zero] at this

include g

theorem good_mul (η : S.H S.v →ₜ* Cˣ) (fin : IsOfFinOrder η) : Good (S := S) (χ.comp (S.π S.v) * η) (.id Cˣ) := by
  refine ⟨fun j e => S.base_ne χ g.1 (S.v, j) ?_, fun j => ?_⟩
  · let ev : (S.H S.v →ₜ* Cˣ) →* C := ⟨⟨fun f => f (S.base S.v), rfl⟩, fun _ _ => rfl⟩
    convert! ev.isOfFinOrder fin.inv using 1
    rw [map_inv]
    exact eq_inv_of_mul_eq_one_left ((mul_right_comm _ _ _).trans e)
  let on : (S.H S.v →ₜ* Cˣ) →* (S.K S.v)ˣ →ₜ* Cˣ := ⟨⟨onUnits, rfl⟩, fun _ _ => rfl⟩
  have e := wt_congr (p := p) (δ := twist (onUnits (S.ψ (S.v, j))) (onUnits (χ.comp (S.π S.v) * η)) (.id Cˣ))
    (δ' := twist (onUnits (S.ψ (S.v, j))) (onUnits (S.π S.v)) χ)
    (((wt_eq_zero_iff (p := p) _).1 (wt_of_finOrder _ (on.isOfFinOrder fin))).mono fun u e => Units.ext (by
      rw [twist_apply, twist_apply]; congr 3; exact mul_eq_left.2 e))
  simpa only [wtPoly, e] using (good g).wt j

theorem exists_cl (b : S.β) : ∃ (d : ℕ) (t : Fin d → S.H b.1) (x : Fin d → H (S.gal b χ)), ∀ w ∈ S.Z b χ, S.cls b χ w = ∑ k, w (t k) • x k := by
  have x := Site.basis g b
  refine ⟨_, x.g, fun k => CrystallineBlocks.cohomologyClassLinearMap b χ ⟨_, x.mem k⟩, fun w m => ?_⟩
  have e : (⟨w, m⟩ : S.Z b χ) = ∑ k, w (x.g k) • ⟨_, x.mem k⟩ := Subtype.ext (by simpa using BallNeighbourhood.self (x.span Classical.ofNonempty) w m)
  exact (congrArg (CrystallineBlocks.cohomologyClassLinearMap b χ) e).trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => (CrystallineBlocks.cohomologyClassLinearMap b χ).map_smul _ _))

theorem exists_m : ∃ m : S.V A →ₗ[A] S.V A, ∀ w : S.V A, (∀ b, w b ∈ S.Z b χ) →
    atV S (m w) ∈ cocycles (rU h (S.π S.v) χ) ∧ atV S (m w) (S.base S.v) = 0 ∧
    L.Maps S (fun g => χ (S.π S.v g)) (fun j => w (S.v, j)) (fun j => m w (S.v, j)) ∧ ∀ b : S.β, b.1 ≠ S.v → m w b = w b := by
  obtain ⟨s, hs⟩ := exists_section (rU_galK_eq_wU h _ χ) (isUnit_det h (good g).ne)
  choose d t x e using exists_cl g
  obtain ⟨f, hf⟩ : ∃ f : S.V A →ₗ[A] Coh (wU h (S.π S.v) χ), ∀ w : S.V A, (∀ b, w b ∈ S.Z b χ) → f w = ∑ j, mu h g j (S.cls (S.v, j) χ (w (S.v, j))) :=
    ⟨∑ j, ∑ k, (LinearMap.proj (t (S.v, j) k) ∘ₗ LinearMap.proj (S.v, j) : S.V A →ₗ[A] A).smulRight (mu h g j (x _ k)), fun w m => by
      simp only [e _ _ (m _), LinearMap.sum_apply, map_sum, map_smul]; rfl⟩
  obtain ⟨m, a, b⟩ : ∃ m : ∀ u, ν → S.V A →ₗ[A] S.H u → A, m S.v = (fun i => (LinearMap.proj i).compLeft _ ∘ₗ s ∘ₗ f) ∧
      ∀ u ≠ S.v, m u = fun i => LinearMap.proj (φ := fun b : S.β => S.H b.1 → A) (u, i) :=
    ⟨Function.update (fun u i => LinearMap.proj (φ := fun b : S.β => S.H b.1 → A) (u, i)) S.v _, Function.update_self .., fun _ n => Function.update_of_ne n ..⟩
  refine ⟨.pi fun b => m b.1 b.2, fun w hw => ?_⟩
  obtain ⟨c, z, k⟩ := (hs (f w) fun g i => m S.v i w g).1 (by rw [a]; rfl)
  exact ⟨c, z, (maps_iff (π := S.π S.v) (χ := χ) (w := fun j => w (S.v, j)) (c := fun i => m S.v i w) h (at_v hw) (good g) c).2 (k.trans (hf w hw)), fun u n => by rw [LinearMap.pi_apply, b _ n]; rfl⟩

omit g in
include h in
theorem exists_isMap : ∃ N : S.Comp L.U, L.IsMap N := by
  choose! m coc base maps off using fun χ (g : χ ∈ S.gen) => exists_m h g
  refine ⟨⟨m, fun χ g w hw ⟨u, i⟩ => ?_, fun χ g w hw i => have := (mem_cocycles_rU_iff h).1 (coc χ g w hw) i; ⟨this.1, congrFun (base χ g w hw) i, this.2⟩⟩,
    fun χ g w hw => ⟨maps χ g w hw, off χ g w hw⟩⟩
  obtain n | rfl := ne_or_eq u S.v
  · rw [off χ g w hw _ n]
  refine funext (row_eq (π := S.π S.v) (χ := χ) (w := fun j => w (S.v, j)) (c := fun j => m χ w (S.v, j)) (i := i) h (at_v hw)
    (CrystallineBlocks.hom_r S) (good g) (coc χ g w hw) (maps χ g w hw) (congrFun (base χ g w hw) i)
    (fun j => ?_) fun t j => (h.rep.red_eq t i j).trans (ite_congr rfl (by rintro rfl; rfl) fun _ => rfl))
  rw [map_eq_of_mem (CrystallineBlocks.hom_r S) (fun _ m => m) (h.red_eq i j), apply_ite (Per.map _), map_zero]

variable {N : S.Comp L.U} (n : L.IsMap N) {w : S.V A}

variable (N) in
theorem m_mem (hw : ∀ b, w b ∈ S.Z b χ) : atV S (N.m χ w) ∈ cocycles (rU h (S.π S.v) χ) :=
  (mem_cocycles_rU_iff h).2 fun i => (N.coc χ g w hw i).imp_right And.right

variable (N) in
theorem m_base (hw : ∀ b, w b ∈ S.Z b χ) : atV S (N.m χ w) (S.base S.v) = 0 := funext fun i => (N.coc χ g w hw i).2.1

include n h

theorem m_cls (hw : ∀ b, w b ∈ S.Z b χ) : ofGal (wU h (S.π S.v) χ) (atV S (N.m χ w)) = ∑ j, mu h g j (S.cls (S.v, j) χ (w (S.v, j))) :=
  (maps_iff (π := S.π S.v) (χ := χ) (w := fun j => w (S.v, j)) (c := fun j => N.m χ w (S.v, j)) h (at_v hw) (good g) (m_mem h g N hw)).1 (n χ g w hw).1

theorem m_off (hw : ∀ b, w b ∈ S.Z b χ) (b) (o : ¬ S.Up b) : N.m χ w b = w b := by
  obtain ⟨u, i⟩ := b
  obtain e | rfl := ne_or_eq u S.v
  · exact (n χ g w hw).2 _ e
  have k (j) := h.off i j (.inl fun m => o ⟨rfl, m⟩)
  exact funext (row_eq (π := S.π S.v) (χ := χ) (w := fun j => w (S.v, j)) (c := fun j => N.m χ w (S.v, j)) (i := i) h (at_v hw)
    .id (good g) (m_mem h g N hw) (n χ g w hw).1 (N.coc χ g w hw i).2.1
    (fun j => by simp only [Per.map_id]; exact (k j).1) fun t j => (k j).2 t)

theorem m_congr (h' : L'.Adapted S) {I : Ideal A} (l : L'.l = L.l) (u : ∀ (g : S.H S.v) i j, L'.U g i j - L.U g i j ∈ I)
    (x : ∀ i j, L'.X i j - L.X i j ∈ I.map (algebraMap A (Per p A))) {N' : S.Comp L'.U} (n' : L'.IsMap N')
    (hw : ∀ b, w b ∈ S.Z b χ) (b t) : N'.m χ w b t - N.m χ w b t ∈ I := by
  obtain ⟨v, i⟩ := b
  obtain e | rfl := ne_or_eq v S.v
  · rw [(n χ g w hw).2 _ e, (n' χ g w hw).2 _ e, sub_self]; exact zero_mem _
  obtain rfl | ne := eq_or_ne I ⊤
  · trivial
  obtain ⟨B, _, _, _, f, hf, z⟩ := exists_quot S ne
  simp only [← z, map_sub, sub_eq_zero] at u ⊢
  let r := matrixRepBaseChange f hf.cont (rU h (S.π S.v) χ)
  have e (g i j) : f (rU h' (S.π S.v) χ g i j) = r g i j := by
    simp only [r, matrixRepBaseChange_apply, localTwistRep_apply, Matrix.smul_apply]; simp only [Algebra.smul_def, map_mul, u]
  have k : Over f (wU h (S.π S.v) χ) (r.comp weilToGalois) := ⟨hf, fun _ _ _ => rfl⟩
  have k' : Over f (wU h' (S.π S.v) χ) (r.comp weilToGalois) := ⟨hf, fun _ => e _⟩
  refine congrFun₂ (eq_of_ofGal (r := r) (ρ := r.comp weilToGalois) (b := S.base S.v) (fun _ => rfl) ?_ (map_mem hf.cont e (m_mem h' g N' hw))
    (map_mem hf.cont (fun _ _ _ => rfl) (m_mem h g N hw)) (by simp only [m_base g _ hw]) ?_) t i
  · have := (isUnit_det h (good g).ne).map f
    rwa [f.map_det, map_sub, map_one] at this
  rw [← map_ofGal (rU_galK_eq_wU h _ χ) k (m_mem h g N hw), ← map_ofGal (rU_galK_eq_wU h' _ χ) k' (m_mem h' g N' hw), m_cls h g n hw, m_cls h' g n' hw, map_sum, map_sum]
  suffices ∀ j y, k'.map ((good g).mu h' j y) = k.map ((good g).mu h j y) from Finset.sum_congr rfl fun j _ => this j _
  refine fun j => ((good g).bij h j).2.forall.2 fun y => ?_
  obtain ⟨c, m, rfl⟩ := Coh.exists_cls y
  have : (lo h (S.π S.v) χ j).mul (cls _ c) = (lo h' (S.π S.v) χ j).mul (cls _ c) := by rw [IsPeriod.mul_cls _ m, IsPeriod.mul_cls _ m, l]
  rw [(good g).mu_lo h, this, (good g).mu_lo h', IsPeriod.mul_cls _ m, IsPeriod.mul_cls _ m, k.map_cls ((col h _ χ j).mem m), k'.map_cls ((col h' _ χ j).mem m)]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_mul, map_eq_of_mem hf (fun a => (z a).2) (x _ _)]

omit n in
variable (N) in
theorem m_surj {c} (m : c ∈ cocycles (rU h (S.π S.v) χ)) (b : c (S.base S.v) = 0) : ∃ w : S.V A, (∀ b, w b ∈ S.Z b χ) ∧ atV S (N.m χ w) = c := by
  have := IsArtinianRing.of_finite C A
  obtain ⟨I, hI⟩ : ∃ I : Ideal A, ∀ g i, c g i ∈ I := ⟨⊤, fun _ _ => trivial⟩
  induction I using WellFoundedLT.induction generalizing c with | _ I ih
  obtain rfl | ne := eq_or_ne I ⊥
  · exact ⟨0, fun _ => zero_mem _, by rw [map_zero]; exact funext₂ fun g i => (hI g i).symm⟩
  obtain ⟨μ, ϑ, mem, one, small⟩ := exists_small C ne
  choose y hy e using fun i => Site.exists_red (b := (S.v, i)) (k := fun t => μ (c t i)) g
    ⟨(S.continuous_linear μ).comp ((mem_cocycles_rU_iff h).1 m i).1, by simp [b], fun s t => by
      simp [((mem_cocycles_rU_iff h).1 m i).2, small _ (hI _ _), h.rep.red_eq, mul_assoc]⟩
  obtain ⟨w, hw, ew⟩ : ∃ w : S.V A, (∀ b, w b ∈ S.Z b χ) ∧ ∀ i, w (S.v, i) = y i :=
    ⟨fun b => (Pi.single S.v y : ∀ u, ν → S.H u → A) b.1 b.2, fun ⟨u, i⟩ => by obtain e | rfl := ne_or_eq u S.v; exacts [by simp [e], by simpa using hy i], by simp⟩
  let J : Ideal A := ⟨I.toAddSubmonoid ⊓ μ.ker.toAddSubmonoid, fun a x m => ⟨I.mul_mem_left a m.1, (small x m.1 a).trans (mul_eq_zero_of_right _ m.2)⟩⟩
  obtain ⟨w', hw', e'⟩ := ih J (SetLike.lt_iff_le_and_exists.2 ⟨fun _ m => m.1, ϑ, mem, fun m => one_ne_zero (one.symm.trans m.2)⟩)
    (sub_mem m (Submodule.smul_mem _ ϑ (m_mem h g N hw))) (by simp [b, m_base g N hw]) fun t i => ⟨I.sub_mem (hI t i) (I.mul_mem_right _ mem),
      show μ (c t i - ϑ * N.m χ w (S.v, i) t) = 0 by rw [map_sub, mul_comm, small _ mem, one, mul_one, ← red_apply, N.red_eq χ g w hw (S.v, i), ew, e, sub_self]⟩
  exact ⟨w' + ϑ • w, fun b => add_mem (hw' b) (Submodule.smul_mem _ _ (hw b)), by simp [e']⟩

end ArtinSoluble.L.Crys.CrystallineNaturality
