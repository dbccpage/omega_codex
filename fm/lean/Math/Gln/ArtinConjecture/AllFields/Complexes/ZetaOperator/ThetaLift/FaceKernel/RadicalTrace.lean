import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Locality.AbstractLocality
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LatticeCount.SmoothFamilies
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.RadicalTrace
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.KroneckerKernel
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.CellTrace
noncomputable section
open scoped Classical
open Function Topology
namespace ArtinAllFields.Zeta.ZetaThetaLift.FaceKernel
open Matrix Ch ArtinAllFields.Cx Lc Blk
open Bd.Loc hiding cut
open ArtinAllFields.Cx.End (toSupportedOnPlaces_mulVec)
open scoped ArtinAllFields.Cx.End
open Kron (IsTest IsDist kuhn)
open EndMap (lq em)
open ArtinSoluble.Z.K (cob_map)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈ ev_idem ev_ext)
attribute [-simp] coe_units_inv
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  (X : Side p K) (S : Set (Pl K)) (b : Bool)

open Kron.MonicAffineCocycles Equiv in
theorem tor_append {G : Type} [AddCommGroup G] {k l : ℕ} (a c : List G → R) (t : Fin k ⊕ Fin l → G) (L : AddSubgroup G) (mem : ∀ i, t i ∈ L)
    (inv : ∀ x ∈ L, ∀ s : List G, c (s.map (x + ·)) = c s) (z : ∀ (u : Fin k → _) i j, u i = .inr j → tor a (t ∘ u) = 0) :
    tor (fun s => a (s.take (k + 1)) * c (s.drop k)) (t ∘ finSumFinEquiv.symm) = tor a (t ∘ .inl) * tor c (t ∘ .inr) := by
  have tk (t : Fin (k + l) → G) : (path t).take (k + 1) = path (t ∘ Fin.castAdd l) := List.ext_getElem (by simp [path]) fun i _ h => by
    simp only [path, List.length_ofFn, List.getElem_take, List.getElem_ofFn, psum, Fin.sum_univ_add] at h ⊢
    exact add_eq_left.2 (Finset.sum_eq_zero fun j _ => if_neg (by simp; omega))
  have dr (t : Fin (k + l) → G) : (path t).drop k = (path (t ∘ Fin.natAdd k)).map (∑ i, t (Fin.castAdd l i) + ·) :=
    List.ext_getElem (by simp [path]; omega) fun i _ _ => by
      simp only [path, List.getElem_drop, List.getElem_map, List.getElem_ofFn, psum, Fin.sum_univ_add]
      exact congrArg₂ _ (Finset.sum_congr rfl fun j _ => if_pos (by simp; omega)) (by simp)
  let F (π : Perm (Fin k ⊕ Fin l)) := (π.sign : ℤ) • (a (path (t ∘ π ∘ .inl)) * c (path (t ∘ π ∘ .inr)))
  have key {_ : Fintype (Perm.sumCongrHom (Fin k) (Fin l)).range} (π) : ∑ σ : (Perm.sumCongrHom (Fin k) (Fin l)).range, F (π * σ) = (π.sign : ℤ) • (tor a (t ∘ π ∘ .inl) * tor c (t ∘ π ∘ .inr)) := by
    rw [← (MonoidHom.ofInjective Perm.sumCongrHom_injective).bijective.sum_comp, Fintype.sum_prod_type, tor_eq, tor_eq, Finset.sum_mul_sum]
    simp only [Finset.smul_sum, MonoidHom.ofInjective_apply]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    simp [F, comp_def]; ring
  obtain ⟨T, co, one⟩ := (Perm.sumCongrHom (Fin k) (Fin l)).range.exists_isComplement_left 1
  trans ∑ π, F π
  · rw [tor_eq, ← finSumFinEquiv.permCongr.sum_comp]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [tk, dr, inv _ (L.sum_mem fun _ _ => by exact mem _)]
    simp [F, comp_def]
  rw [← Bijective.sum_comp co, Fintype.sum_prod_type, Fintype.sum_eq_single ⟨1, one⟩ fun π ne => ?_]
  · exact (key 1).trans (by simp)
  refine (key π).trans (by_contra fun h => ne (congrArg Prod.fst (@co.1 (π, 1) (⟨1, one⟩, ⟨π, ?_⟩) (by simp))))
  refine Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl (Set.forall_mem_range.2 fun i => ?_)
  rcases e : π.1 (.inl i) with j | j
  exacts [⟨j, rfl⟩, (h (by simp [z (π.1 ∘ .inl) i j e])).elim]

def lastColumnPlaces : Set (Pl K) := if b then X.Pᶜ else X.P

variable (n) in
abbrev Col : Type := supportedOnPlaces (Fin n) (lastColumnPlaces X b)
variable (n) in
abbrev CellCoordinates₂ : Type := supportedOnPlaces (Fin n) (X.cellPlaces S b)

variable (n K) in
def IntegralAdelicVectors₃ : AddSubgroup (Fin n → Af K) := .pi .univ fun _ => (integralFiniteAdeles₈ K).toAddSubgroup

theorem mem_integralAdelicVectors_iff {x : Fin n → Af K} : x ∈ IntegralAdelicVectors₃ n K ↔ ∀ i, x i ∈ integralFiniteAdeles₈ K := Set.mem_univ_pi

theorem isTest_univ_Ints : IsTest .univ (IntegralAdelicVectors₃ n K : Set (Fin n → Af K)) :=
  ⟨isCompact_univ_pi fun _ => ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles, isOpen_set_pi Set.finite_univ fun _ _ => ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂, Set.subset_univ _⟩

theorem idem_smul_mem_Ints_iff {x : Fin n → Af K} : idem Sᶜ • x ∈ IntegralAdelicVectors₃ n K ∧ idem S • x ∈ IntegralAdelicVectors₃ n K ↔ x ∈ IntegralAdelicVectors₃ n K := by
  have i (T : Set (Pl K)) (h : x ∈ IntegralAdelicVectors₃ n K) : idem T • x ∈ IntegralAdelicVectors₃ n K := mem_integralAdelicVectors_iff.2 fun i =>
    (integralFiniteAdeles₈ K).mul_mem (fun v => by by_cases v ∈ T <;> simp [ArtinSoluble.Z.K.Ad.val_eq, ev_idem, *]) (mem_integralAdelicVectors_iff.1 h i)
  exact ⟨fun h => by simpa [← add_smul] using add_mem h.2 h.1, fun h => ⟨i _ h, i _ h⟩⟩

theorem closed_val {T : Set (Pl K)} : IsClosedEmbedding (Subtype.val : supportedOnPlaces (Fin n) T → _) :=
  LeftInverse.isClosedEmbedding toPl_val_eq_self continuous_toPl_supportedOnPlaces continuous_subtype_val

variable (tr : List (Col n X b × GA K n) → Set (Col n X b) → R)

structure IsColTr : Prop extends IsTr (deg K * n) 1 tr where
  onS : ∀ s, tr (List.map (Prod.map (idem S • ·) (part S)) s) = tr s
  unit : ∃ (a : _) (t : Fin (Cx.deg K * n) → Col n X b), (∀ i, (t i).1 ∈ IntegralAdelicVectors₃ n K) ∧
    IsUnit (kuhn (tr · (Subtype.val ⁻¹' IntegralAdelicVectors₃ n K)) fun I => (∑ i ∈ I, t i, a))

def cone (V : Set (Fin n → Af K)) : Set (Col n X b × CellCoordinates₂ n X S b) := {z | idem Sᶜ • z.1.1 ∈ IntegralAdelicVectors₃ n K ∧ z.2.1 + idem S • z.1.1 ∈ V}

def integralColumnTranslate (ψ : (Fin n → Af K) → W) (z : Col n X b × CellCoordinates₂ n X S b) : W := if idem Sᶜ • z.1.1 ∈ IntegralAdelicVectors₃ n K then ψ (z.2.1 + idem S • z.1.1) else 0

variable (n) in
abbrev RVx : Type := (Col n X b × GA K n) × GeneralLinearOver K (n + 1)

def radTr : List (RVx n X b) → Set (Fin n → Af K) → R :=
  fibrewiseCupProduct (deg K * n) (fun s => tr (s.map Prod.fst)) fun s V q => X.cellTr n R S b (s.map Prod.snd) (Prod.mk q ⁻¹' cone X S b V)

def linearPartOnS : par (endSub n K b) →* GA K n := (part S).comp ((ad true).comp ((em X).comp (lq n K b)))

def org (γ : par (endSub n K b)) : Col n X b := toSupportedOnPlaces _ (idem S • Tr.af γ 0)

def mvR (γ : par (endSub n K b)) (v : RVx n X b) : RVx n X b := ((org X S b γ + linearPartOnS X S b γ • v.1.1, linearPartOnS X S b γ * v.1.2), γ.1 * v.2)

def radicalLeviProduct (w : Fin n → K) (m : LeviBlockGroup n K) : par (endSub n K b) := ⟨rad b w * levi m, (mem_par_end b).2 ⟨w, m, rfl⟩⟩

variable {X S b tr}

theorem exists_pmk_eq (γ : par (endSub n K b)) : ∃ w m, radicalLeviProduct b w m = γ := ⟨_, _, Subtype.ext (split_spec γ.2)⟩
@[simp] theorem lq_parabolicMk (w m) : lq n K b (radicalLeviProduct b w m) = m := congrArg Prod.snd (split_eq b w m)

theorem af_pmk_eq_diag_add_mulVec (w : Fin n → K) (m x) : Tr.af (radicalLeviProduct b w m) x = ArtinSoluble.Z.K.Ad.diag w + (rat (ad b m)).val *ᵥ x := congrArg Prod.fst (split_rat w m x)

theorem af_eq_add_mulVec (γ : par (endSub n K b)) (x) : Tr.af γ x = Tr.af γ 0 + (rat (ad b (lq n K b γ))).val *ᵥ x := by
  obtain ⟨w, m, rfl⟩ := exists_pmk_eq γ
  simp [af_pmk_eq_diag_add_mulVec]

theorem val_smul {T : Set (Pl K)} (g : GA K n) (q : supportedOnPlaces (Fin n) T) : (g • q).1 = g.val *ᵥ q.1 := rfl

theorem val_linearPartOnS_smul (γ) (q : Col n X b) : (linearPartOnS X S b γ • q).1 = idem S • ((rat (ad b (lq n K b γ))).val *ᵥ q.1) + idem Sᶜ • q.1 := by
  have k (m : LeviBlockGroup n K) : idem (lastColumnPlaces X b) • (ad true (em X m)).val = idem (lastColumnPlaces X b) • (rat (ad b m)).val := part_eq_iff.1 <| ga_ext fun v => by
    have e (m : LeviBlockGroup n (Af K)) : evG v (ad true m) = ad true (evG v m.1, evG v m.2) := map_ad (ev v) m
    rw [evalGL_part, evalGL_part]
    refine ite_congr rfl (fun h => ?_) fun _ => rfl
    rw [e, show em X m = (X.emb m.1, X.emb m.2) from rfl, evalGL_emb, evalGL_emb, evalGL_rat]
    refine (map_ad (algebraMap K _) (_, _)).symm.trans (congrArg _ (Units.ext ?_))
    cases b <;> simp [lastColumnPlaces] at h <;> simp [h, val_ad, ← map_inv, val_inverseTranspose]
  have := congrArg (· *ᵥ q.1) (k (lq n K b γ))
  simp only [smul_mulVec, ← mulVec_smul, mem_supportedOnPlaces.1 q.2] at this
  simp [val_smul, linearPartOnS, val_part, add_mulVec, smul_mulVec, this]

theorem origin_mul_eq_add_smul (γ δ : par (endSub n K b)) : org X S b (γ * δ) = org X S b γ + linearPartOnS X S b γ • org X S b δ := Subtype.ext <| by
  rw [Submodule.coe_add, val_linearPartOnS_smul, org, Tr.af_mul_apply₂, af_eq_add_mulVec]
  simp only [org, val_toPl_eq_idem_smul, mulVec_smul, idem_compl]
  match_scalars <;> have := idem_sq S <;> grind

variable (lev : IsLev p S)
include lev

variable (X b) in
theorem idem_cell : idem (X.cellPlaces S b) = 1 - idem S * idem (lastColumnPlaces X b) := ev_ext fun v => by
  have : v ∈ X.P → v ∈ S := fun h => lev.wild (X.nonempty.2.le h)
  cases b <;> by_cases v ∈ X.P <;> by_cases v ∈ S <;> simp_all [ev_idem, Side.cellPlaces, lastColumnPlaces]

theorem toPl_cellPlaces_idem_smul_col (q : Col n X b) : toSupportedOnPlaces (X.cellPlaces S b) (idem S • q.1) = 0 := Subtype.ext <| by
  rw [val_toPl_eq_idem_smul, smul_comm, idem_cell X b lev, sub_smul, mul_smul, mem_supportedOnPlaces.1 q.2]; simp [smul_sub, smul_smul]

theorem test_cone {V} (t : IsTest .univ V) : IsTest .univ (cone (n := n) X S b V) := by
  refine test_pre (e := fun z : Col n X b × CellCoordinates₂ n X S b => (idem Sᶜ • z.1.1, z.2.1 + idem S • z.1.1)) (LeftInverse.isClosedEmbedding
    (f := fun z => (toSupportedOnPlaces _ (z.2 - (toSupportedOnPlaces (X.cellPlaces S b) z.2).1 + z.1), toSupportedOnPlaces _ z.2)) (fun z => ?_) ?_ (by fun_prop)) (isTest_univ_Ints.prod t).univ
  · simp only [(toSupportedOnPlaces (X.cellPlaces S b)).map_add, toPl_cellPlaces_idem_smul_col lev, add_zero, toPl_val_eq_self, add_sub_cancel_left, ← add_smul, Kron.idem_add_compl, one_smul]
  · exact (continuous_toPl_supportedOnPlaces.comp ((continuous_snd.sub (continuous_snd.const_smul (idem (X.cellPlaces S b)))).add continuous_fst)).prodMk
      (continuous_toPl_supportedOnPlaces.comp continuous_snd)

variable (X b) in
theorem isSch_coneF {ψ : (Fin n → Af K) → W} (h : IsSch .univ ψ) : IsSch .univ (integralColumnTranslate X S b ψ) := by
  refine h.induction (P := fun ψ => IsSch .univ (integralColumnTranslate X S b ψ)) ?_ (fun f g a c => ?_) fun U x t => ?_
  · unfold integralColumnTranslate; simpa using IsSch.zero
  · convert a.add c using 1; ext; simp [integralColumnTranslate, ite_add_zero]
  · convert IsSch.ite (test_cone (X := X) (b := b) lev t) (ψ x) using 1; ext; rw [integralColumnTranslate, ← ite_and]; congr

variable (n R X b) in
theorem cell_co : (X.cellSite n R S b).IsCocycle (deg K * n) (X.cellTr n R S b) := (Side.isCellTrace lev).cocycle

theorem cell_eqv (ch : (p : R) = 0) (γ : par (endSub n K b)) (s : List _) {U} (t : IsTest .univ U) :
    X.cellTr n R S b (s.map (γ.1 * ·)) ((toSupportedOnPlaces _ (Tr.af γ 0) + rat (ad b (lq n K b γ)) • ·) '' U) = X.cellTr n R S b s U := by
  rw [← (cell_co n R X b lev).sym _ ⟨γ, rfl⟩ s U trivial t]
  simp only [Side.cellWt, RankOneMeasure.eps_eq_one X ch, Units.val_one, one_mul]
  exact congrArg _ (Set.image_congr' fun w => .trans (by simp [toSupportedOnPlaces_mulVec]) (congrArg (toSupportedOnPlaces _) (af_eq_add_mulVec γ w.1)).symm)

variable (h : IsColTr X S b tr)
include h

theorem integ_radTr {ψ : (Fin n → Af K) → W} (sc : IsSch .univ ψ) (s) : integ (radTr X S b tr s) ψ =
    aw (deg K * n) (fun t u => integ (tr (t.map Prod.fst)) fun q => integ (X.cellTr n R S b (u.map Prod.snd)) fun w => integralColumnTranslate X S b ψ (q, w)) s := by
  refine .trans (Bd.LatticeCount₂.integ_eq fun x ne => ?_)
    (Bd.LatticeCount₂.fubini (fun _ => (cell_co n R X b lev).dist _ trivial) (fun _ _ => .const _) (h.dist _) (isSch_coneF X b lev sc))
  rw [show integralColumnTranslate X S b ψ ⁻¹' {x} = cone X S b (ψ ⁻¹' {x}) by ext; simp [integralColumnTranslate, cone, ite_eq_iff, ne.symm]]; rfl

variable (ch : (p : R) = 0)
include ch

theorem rad_co : Kron.Site.IsCocycle ⟨fun _ => True, .univ, fun _ => .univ, Set.range fun γ => (mvR X S b γ, Tr.af γ, 1)⟩ (2 * (deg K * n)) (radTr X S b tr) := by
  have c := cell_co n R X b lev
  have te {V} (t : IsTest .univ V) (q) : IsTest .univ (Prod.mk q ⁻¹' cone (n := n) X S b V) := test_slice (test_cone lev t) q
  have sch (s V) (t : IsTest .univ V) : IsSch .univ fun q => X.cellTr n R S b s (Prod.mk q ⁻¹' cone X S b V) :=
    isSchwartz_measure_fibre (fun _ => (c.dist s trivial).empty) (fun _ _ => .const _) (test_cone lev t)
  have nil : tr [] = 0 := h.deg _ (by simp)
  refine ⟨fibrewiseCupProduct_cochain _ rfl (fun _ _ _ _ => trivial) nil (fun _ => h.dist _) (fun _ => sch _) (fun s q U V t u j => ?_) ?_ ?_, fun s l => ?_, fun s V _ t => ?_⟩
  · exact .trans (congrArg _ (Set.ext fun _ => and_or_left)) (c.dist _ trivial _ _ (te t q) (te u q)
      (Set.disjoint_left.2 fun _ x y => Set.disjoint_left.1 j x.2 y.2))
  · intro _ _ t _ _ u U V _ j _ le
    rw [show V = ∅ by simpa [Set.disjoint_univ.1 j, cone, (c.dist _ trivial).empty] using le, (h.dist _).empty]
  · rintro _ ⟨γ, rfl⟩
    refine ⟨(Tr.afH γ).isHomeomorph, _, 1, AffineBundleData.homeo_aff (org X S b γ) (linearPartOnS X S b γ), fun s V t => ?_, fun s V q _ t => congrArg (1 * ·) ?_⟩
    · rw [← h.eqv (org X S b γ) (linearPartOnS X S b γ) _ V t, List.map_map, List.map_map]; rfl
    rw [← cell_eqv lev ch γ _ (te t q), List.map_map, List.map_map]
    have o := AffineBundleData.homeo_aff (toSupportedOnPlaces (X.cellPlaces S b) (Tr.af γ 0)) (rat (ad b (lq n K b γ)))
    refine congrArg (X.cellTr n R S b _) (Set.ext (o.surjective.forall.2 fun w => .trans ?_ o.injective.mem_set_image.symm))
    refine and_congr (iff_of_eq (congrArg (· ∈ IntegralAdelicVectors₃ n K) ?_)) (.trans (iff_of_eq (congrArg (· ∈ Tr.af γ '' V) (?_ : _ = Tr.af γ _))) (Tr.afH γ).injective.mem_set_image)
    on_goal 2 => rw [af_eq_add_mulVec γ (_ + _)]
    all_goals
      simp only [Submodule.coe_add, val_linearPartOnS_smul]
      simp only [val_smul, org, val_toPl_eq_idem_smul, idem_compl, idem_cell X b lev, mulVec_add, mulVec_smul]
      match_scalars <;> have := idem_sq S <;> grind only
  · ext; rw [radTr, fibrewiseCupProduct, h.deg _ (by simp; omega), zero_integ]; rfl
  · rw [radTr, cob_fibrewiseCupProduct _ (by exact nil) (by exact fun _ => h.dist _) (by exact fun _ => sch _ V t)]
    have z (s : List (RVx n X b)) (q) := (cob_map Prod.snd _ s).symm.trans (c.closed _ _ trivial (te t q))
    simp only [fibrewiseCupProduct, z, integ_zero (h.dist _).empty, mul_zero, add_zero]
    exact integ_eq_zero (sch _ V t) fun U u _ => (cob_map _ (tr · U) _).symm.trans (h.closed _ U u)

set_option maxHeartbeats 300000 in
open Kron.MonicAffineCocycles in
open scoped Pointwise in
theorem rad_unit : ∃ (x : RVx n X b) (t : Fin (2 * (deg K * n)) → Fin n → K) (U : _), IsTest .univ U ∧ (∀ i, (ArtinSoluble.Z.K.Ad.diag (t i) + ·) '' U = U) ∧
    IsUnit (kuhn (radTr X S b tr · U) fun T => mvR X S b (radicalLeviProduct b (∑ i ∈ T, t i) 1) x) := by
  obtain ⟨γ, u, U, hU, int, fix, one⟩ : ∃ (γ : _) (u : Fin (deg K * n) → Fin n → K) (U : _), IsTest .univ U ∧ (∀ i, ArtinSoluble.Z.K.Ad.diag (u i) ∈ IntegralAdelicVectors₃ n K) ∧
      (∀ i, (toSupportedOnPlaces _ (ArtinSoluble.Z.K.Ad.diag (p • u i)) + ·) '' U = U) ∧ kuhn (X.cellTr n R S b · U) (fun T => rad b (∑ i ∈ T, p • u i) * γ) = 1 := by
    obtain ⟨t, U, hU, fix, one⟩ := (Side.isCellTrace (X := X) (n := n) (R := R) (b := b) lev).unit
    obtain ⟨M, M0, int⟩ := ArtinSoluble.Z.K.Ad.absorb (Set.finite_range fun i => ArtinSoluble.Z.K.Ad.diag (t i)).isCompact (isTest_univ_Ints.isOpen.mem_nhds (IntegralAdelicVectors₃ n K).zero_mem)
    obtain ⟨m, hm⟩ : ∃ m : LeviBlockGroup n K, ∀ w, (ad b m).val *ᵥ w = p • M • w := by
      let k := GeneralLinearGroup.scalar (Fin 1) (Units.mk0 (p * M : K) (by simp [M0, NeZero.ne]))
      exact ⟨(1, if b then k⁻¹ else k), fun w => by ext; cases b <;> simp [val_ad, k, smul_mulVec, mul_assoc, mul_apply, Matrix.natCast_apply]⟩
    have sm (w : Fin n → K) : toSupportedOnPlaces (X.cellPlaces S b) (ArtinSoluble.Z.K.Ad.diag (p • M • w)) = rat (ad b m) • toSupportedOnPlaces (X.cellPlaces S b) (ArtinSoluble.Z.K.Ad.diag w) := by
      rw [← hm, ← toSupportedOnPlaces_mulVec]; exact congrArg _ (funext (RingHom.map_mulVec (algebraMap K (Af K)) _ _))
    refine ⟨levi m, fun i => M • t i, _, test_image (isHomeomorph_smul (rat (ad b m))) hU, fun i => (map_nsmul ArtinSoluble.Z.K.Ad.diag M (t i)).symm ▸ int _ ⟨i, rfl⟩,
      fun i => ?_, .trans ?_ one⟩
    · conv_rhs => rw [← fix i]
      simp only [Set.image_image, sm, smul_add]; rfl
    · simp only [← cell_eqv lev ch (radicalLeviProduct b 0 m) _ hU, af_pmk_eq_diag_add_mulVec, lq_parabolicMk, map_zero, mulVec_zero, zero_add]
      simp only [kuhn, List.map_ofFn, comp_def, radicalLeviProduct, rad_zero, one_mul, levi_rad, hm, Finset.smul_sum]
  let I : Set (Col n X b) := Subtype.val ⁻¹' IntegralAdelicVectors₃ n K
  have hI : IsTest .univ I := test_pre closed_val isTest_univ_Ints
  obtain ⟨f, hf⟩ : ∃ f : (Fin n → Af K) →+ Col n X b, ⇑f = fun x => toSupportedOnPlaces _ (idem S • x) := ⟨(toSupportedOnPlaces _).toAddMonoidHom.comp (DistribSMul.toAddMonoidHom _ (idem S)), rfl⟩
  have fc : Continuous f := by rw [hf]; exact continuous_toPl_supportedOnPlaces.comp' (continuous_const_smul (idem S))
  have fq (q : Col n X b) : f (idem S • q.1) = idem S • q := by simp [hf, smul_smul]
  have sum (x) : (f x).1 + (toSupportedOnPlaces (X.cellPlaces S b) x).1 = x := by
    simp only [hf, val_toPl_eq_idem_smul]
    rw [idem_cell X b lev]; module
  let A := ((IntegralAdelicVectors₃ n K).comap (supportedOnPlaces (Fin n) (lastColumnPlaces X b)).subtype.toAddMonoidHom).comap f
  let B := (AddAction.stabilizer (CellCoordinates₂ n X S b) U).comap (toSupportedOnPlaces _).toAddMonoidHom
  have o : IsOpen (AddAction.stabilizer (CellCoordinates₂ n X S b) U : Set (CellCoordinates₂ n X S b)) := by
    obtain ⟨V, nh, le⟩ := compact_open_separated_add_left hU.compact hU.isOpen subset_rfl
    refine AddSubgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (Filter.inter_mem nh (neg_mem_nhds_zero _ nh)) fun x hx => ?_)
    exact Set.Subset.antisymm ((Set.vadd_set_subset_add hx.1).trans le) fun y hy => ⟨_, le (Set.add_mem_add (Set.mem_neg.1 hx.2) hy), add_neg_cancel_left x y⟩
  obtain ⟨a, t, mem, un⟩ : ∃ (a : _) (t : Fin (deg K * n) → Fin n → K), (∀ i, ArtinSoluble.Z.K.Ad.diag (t i) ∈ A ⊓ B) ∧
      IsUnit (kuhn (tr · I) fun T => (∑ i ∈ T, f (ArtinSoluble.Z.K.Ad.diag (t i)), a)) := by
    obtain ⟨a, t, mem, un⟩ := h.unit
    have lc : IsLocallyConstant fun t : Fin (deg K * n) → Fin n → Af K => kuhn (tr · I) fun T => (∑ i ∈ T, f (t i), part S a) := by
      let _ : TopologicalSpace R := ⊥
      have : DiscreteTopology R := ⟨rfl⟩
      exact (IsLocallyConstant.iff_continuous _).2 (continuous_finset_sum _ fun σ _ => ((h.lc _ hI).continuous.comp (by fun_prop)).zsmul _)
    have oo : IsOpen ((A : Set (Fin n → Af K)) ∩ B) := (hI.isOpen.preimage fc).inter (o.preimage continuous_toPl_supportedOnPlaces)
    obtain ⟨t', m, un⟩ := (DenseRange.piMap fun _ : Fin (deg K * n) => ArtinSoluble.Z.K.Ad.dense_diag).exists_mem_open
      ((isOpen_set_pi Set.finite_univ fun _ _ => oo).inter (lc {r | IsUnit r})) ⟨fun i => idem S • (t i).1, fun i _ =>
        ⟨Set.mem_of_eq_of_mem (s := I) (fq _) ((idem_smul_mem_Ints_iff S).2 (mem i)).2, (congrArg (· +ᵥ U) (toPl_cellPlaces_idem_smul_col lev (t i))).trans (zero_vadd _ U)⟩, by
          rw [← funext h.onS, Kron.kuhn_map _ _ (tr · I)] at un
          simpa only [Set.mem_preimage, Set.mem_setOf, fq, Prod.map_apply, Finset.smul_sum] using un⟩
    exact ⟨_, t', fun i => m i trivial, un⟩
  have mu (i) : u i ∈ A.comap ArtinSoluble.Z.K.Ad.diag := by
    show (f _).1 ∈ IntegralAdelicVectors₃ n K
    simp only [hf, val_toPl_eq_idem_smul]; exact ((idem_smul_mem_Ints_iff (lastColumnPlaces X b)).2 ((idem_smul_mem_Ints_iff S).2 (int i)).2).2
  have mt : ∀ i, Sum.elim t (p • u) i ∈ A.comap ArtinSoluble.Z.K.Ad.diag ∧ Sum.elim t (p • u) i ∈ B.comap ArtinSoluble.Z.K.Ad.diag := Sum.forall.2 ⟨mem, fun i => ⟨nsmul_mem (mu i) p, fix i⟩⟩
  let α (s : List (Fin n → K)) := tr (s.map fun w => (f (ArtinSoluble.Z.K.Ad.diag w), a)) I
  let β (s : List (Fin n → K)) := X.cellTr n R S b (s.map (rad b · * γ)) U
  have fixI (x) (m : x ∈ A) : (f x + ·) '' I = I := vadd_coe_set (s := (IntegralAdelicVectors₃ n K).comap (supportedOnPlaces (Fin n) (lastColumnPlaces X b)).subtype.toAddMonoidHom) m
  have key := tor_append α β (Sum.elim t (p • u)) _ (fun i => (mt i).2) (fun x (m : (toSupportedOnPlaces _ (ArtinSoluble.Z.K.Ad.diag x) + ·) '' U = U) s => by
    have := cell_eqv lev ch (radicalLeviProduct b x 1) (s.map (rad b · * γ)) hU
    simp only [af_pmk_eq_diag_add_mulVec, lq_parabolicMk, map_one, one_smul, mulVec_zero, add_zero, m] at this
    simpa [β, radicalLeviProduct, comp_def, rad_add, mul_assoc] using this) fun v i j e => by
    obtain ⟨F, hF⟩ := Tori.exists_alt (0 : Fin n → K) (L := A.comap ArtinSoluble.Z.K.Ad.diag) (c := α) (by
      have x : Kron.EulerLocalisation.D α = 0 := funext fun s => (cob_map _ (tr · I) s).symm.trans (h.closed _ I hI)
      have y : ∀ w ∈ A.comap ArtinSoluble.Z.K.Ad.diag, Kron.EulerLocalisation.T w α = α := fun w m => funext fun s => by
        refine .trans (?_ : α (s.map (w + ·)) = _) (h.eqv (f (ArtinSoluble.Z.K.Ad.diag w)) 1 _ I hI)
        simp only [one_smul, fixI _ m]; simp [α, comp_def]
      first | exact ⟨x, y⟩ | exact ⟨y, x⟩) (deg K * n)
    let v' (k) : A.comap ArtinSoluble.Z.K.Ad.diag := ⟨_, (mt (v k)).1⟩
    have := F.map_update_smul v' i p ⟨_, mu j⟩
    rw [show (p : ℤ) • (⟨u j, mu j⟩ : A.comap ArtinSoluble.Z.K.Ad.diag) = v' i from Subtype.ext (by simp [v', e]), update_eq_self, hF, ← Kron.EulerLocalisation.kuhn_eq] at this
    simpa [ch, tor, v'] using this
  let V := f ⁻¹' I ∩ toSupportedOnPlaces _ ⁻¹' U
  have hV (q w) : (q, w) ∈ cone X S b V ↔ q ∈ I ∧ w ∈ U := by
    have z : f w.1 = 0 := Subtype.ext (by simpa using sum w.1)
    simp only [cone, V, Set.mem_setOf, Set.mem_inter_iff, Set.mem_preimage, map_add, fq, z, toPl_cellPlaces_idem_smul_col lev, toPl_val_eq_self, zero_add, add_zero, ← and_assoc]
    exact and_congr_left' (idem_smul_mem_Ints_iff S)
  rw [two_mul]
  refine ⟨((0, a), γ), Sum.elim t (p • u) ∘ finSumFinEquiv.symm, V, test_pre (LeftInverse.isClosedEmbedding
    (f := fun z : Col n X b × CellCoordinates₂ n X S b => z.1.1 + z.2.1) (g := fun x => (f x, toSupportedOnPlaces _ x)) sum (by fun_prop) (fc.prodMk continuous_toPl_supportedOnPlaces)) (hI.prod hU).univ,
    fun i => Set.ext fun x => ?_, ?_⟩
  · have m := mt (finSumFinEquiv.symm i)
    simpa only [V, Set.image_add_left, Set.mem_preimage, Set.mem_inter_iff, map_add, map_neg, Function.comp_apply] using
      and_congr (Set.ext_iff.1 (fixI _ m.1) (f x)) (Set.ext_iff.1 (show (toSupportedOnPlaces _ (ArtinSoluble.Z.K.Ad.diag _) + ·) '' U = U from m.2) (toSupportedOnPlaces _ x))
  refine (congrArg IsUnit ?_).mpr (un.mul ((congrArg IsUnit one).mpr isUnit_one))
  refine .trans (.trans (Kron.kuhn_map _ (fun w => mvR X S b (radicalLeviProduct b w 1) ((0, a), γ)) _).symm (Kron.kuhn_congr fun s l _ => ?_)) (key.trans ?_)
  · have q (r) : (fun q => X.cellTr n R S b r (Prod.mk q ⁻¹' cone X S b V)) = fun q => if q ∈ I then X.cellTr n R S b r U else 0 := by
      ext q; by_cases m : q ∈ I <;> simp [Set.preimage, hV, m, ((cell_co n R X b lev).dist r trivial).empty]
    rw [radTr, fibrewiseCupProduct, q, List.length_map, show s.length - deg K * n = deg K * n + 1 by omega, show s.length - (deg K * n + 1) = deg K * n by omega]
    refine Eq.trans (by convert integ_ite (h.dist _).empty I _) ?_
    simp only [← List.map_take, ← List.map_drop, List.map_map, comp_def, mvR, org, linearPartOnS, MonoidHom.comp_apply, lq_parabolicMk, af_pmk_eq_diag_add_mulVec, map_one]
    simp [α, β, hf, radicalLeviProduct]
  · simp only [tor, α, β, kuhn, List.map_ofFn, comp_def, map_sum, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply]

theorem exists_rad : ∃ fr : GeneralLinearOver K (n + 1) → RVx n X b, (∀ (γ : par (endSub n K b)) g, fr (γ.1 * g) = mvR X S b γ (fr g)) ∧
    IsRadTr b fun s => radTr X S b tr (s.map fr) := by
  obtain ⟨x, t, U, hU, fix, un⟩ := rad_unit lev h ch
  have c := rad_co lev h ch
  have e (γ : par (endSub n K b)) (g) : mvR X S b (ret _ (γ.1 * g)) x = mvR X S b γ (mvR X S b (ret _ g) x) := by
    simp [mvR, ret_mul, origin_mul_eq_add_smul, mul_smul, mul_assoc, add_assoc]
  refine ⟨fun g => mvR X S b (ret _ g) x, e, ⟨⟨c.nil, fun _ => c.dist _, fun _ => c.supp _, ?_⟩, fun s l => c.deg _ (by simpa),
    fun s U a t => (cob_map _ (radTr X S b tr · U) s).symm.trans (c.closed _ U a t)⟩, t, U, hU, fix, ?_⟩
  · rintro _ ⟨γ, rfl⟩ s U a t
    rw [← c.sym _ ⟨γ, rfl⟩ (s.map _) U a t]
    simp only [List.map_map, comp_def, e]; rfl
  · have r (w : Fin n → K) : ret _ (rad b w) = radicalLeviProduct b w 1 := .trans (by simp [radicalLeviProduct]) (ret_val (radicalLeviProduct b w 1))
    simpa only [Kron.kuhn_map _ _ (radTr X S b tr · U), r] using un

end ArtinAllFields.Zeta.ZetaThetaLift.FaceKernel
