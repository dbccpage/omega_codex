import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.LiftDeRham
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.LiftEtaForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.StandardClass
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
namespace Lift
open CompactSupportDeRham
variable {F : Model 𝔈 K} {Λ : Legs F} (𝔅 : FarguesFontaineRing Λ) {N : ℕ} {V V' : Set (Pt p (Hol (LegDisc Λ (LegIndex F N))))} {ε : Fin N → Kˣ →ₜ* ℂ_[p]ˣ}

theorem vol_eq (s) (d : Fin N → Kˣ) : vol s d = vl s d := rfl

theorem isCc_unitFn {ϑ : Kˣ →ₜ* ℂ_[p]ˣ} (h : IsLocallyConstant ϑ) : IsCc (unitFn ϑ) := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_, .intro isCompact_units fun _ h => if_neg h⟩
  have : ∀ᶠ u : Kˣ in 𝓝 a, ‖(u : K)‖ = ‖(a : K)‖ := by
    rw [← map_mul_left_nhds_one, eventually_map]
    filter_upwards [Multivectors.PS.eventually_unit (K := K)] with u hu; rw [Units.val_mul, norm_mul, hu, mul_one]
  filter_upwards [this, h.eventually_eq a] with u x y; simp only [unitFn, x, y]

theorem isCc_torusFn (hε : ∀ k, IsLocallyConstant (ε k)) : IsCc (torusFn ε) := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_, .intro (isCompact_pi_infinite fun _ => isCompact_units) fun t h => ?_⟩
  · filter_upwards [eventually_all.2 fun k => ((isCc_unitFn (hε k)).1.comp_continuous (continuous_apply k)).eventually_eq a] with t h
    exact Finset.prod_congr rfl fun k _ => h k
  · obtain ⟨k, h⟩ := not_forall.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg h)

theorem unitFn_mul (ϑ : Kˣ →ₜ* ℂ_[p]ˣ) {u : Kˣ} (h : ‖(u : K)‖ = 1) (v) : unitFn ϑ (u * v) = (ϑ u : ℂ_[p])⁻¹ * unitFn ϑ v := by
  simp only [unitFn, Units.val_mul, norm_mul, h, one_mul, map_mul, mul_inv, mul_ite, mul_zero]

theorem cc {R S T : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] [CommRing T] [Algebra ℂ_[p] T]
    (f : R →ₐ[ℂ_[p]] S) (g : S →ₐ[ℂ_[p]] T) (x : Pt p T) : (x.comap g).comap f = x.comap (g.comp f) := rfl

theorem tri_iff (d d' : Fin N → Kˣ) (x) (hx : x ∈ spec (MatrixDisc F N)) : x.comap (twoSidedMulPullback F (diag d) (diag d')) ∈ Tri F N ↔ x ∈ Tri F N := by
  refine ⟨fun h => ?_, fun h => mapsTo_tri (upper_diag d).1 (upper_diag d').1 ⟨hx, h⟩⟩
  have := mapsTo_tri (upper_diag d⁻¹).1 (upper_diag d'⁻¹).1 ⟨mapsTo_comap_actY _ _ hx, h⟩
  rwa [cc, actY_comp, map_inv, map_inv, inv_mul_cancel, mul_inv_cancel, actY_one] at this

variable (F N) in
theorem acts_invertibleLocus : Acts (twoSidedMulPullback F) (InvertibleLocus F N) (InvertibleLocus F N ∩ Tri F N) :=
  ⟨actY_one, actY_comp, isSpace_invertibleLocus, ⟨_, isClosed_tri, rfl⟩, mapsTo_invertibleLocus,
    fun d d' _ h => ⟨mapsTo_invertibleLocus _ _ h.1, mapsTo_tri (upper_diag d).1 (upper_diag d').1 ⟨h.1.1, h.2⟩⟩,
    fun _ h c s _ e => eventually_actY_sub_lt (fun _ m => (h m).1) c s e⟩

variable (V) in
def IsCompactApartSubset : Prop := V ⊆ Apart Λ _ ∧ IsCompact V
theorem IsCompactApartSubset.image (h : IsCompactApartSubset V) (u) : IsCompactApartSubset (Pt.comap (monomialPullback Λ u 1) '' V) :=
  ⟨Set.image_subset_iff.2 fun _ m => mapsTo_apart u 1 (h.1 m), h.2.image (Pt.continuous_comap _)⟩

theorem acts_actMatrixFactor (h : IsCompactApartSubset V) : Acts (actMatrixFactor Λ) (𝔅.X .univ V) (𝔅.TriangularPart V) := by
  refine ⟨actMatrixFactor_one, actMatrixFactor_comp, 𝔅.isSpace isClosed_univ (fun _ m => (h.1 m).1) fun x _ => ⟨V, subset_rfl, h.2, self_mem_nhdsWithin⟩,
    ⟨_, isClosed_tri.preimage (Pt.continuous_comap _), rfl⟩, fun g g' _ m => (𝔅.comap_actMatrixFactor_mem_iff g g').2 m,
    fun d d' z m => ⟨(𝔅.comap_actMatrixFactor_mem_iff _ _).2 m.1, ?_⟩, fun _ h c s _ e => eventually_actMatrixFactor_sub_lt (fun _ m => (h m).1.1) c s e⟩
  rw [Set.mem_preimage, cc, actMatrixFactor_comp_prY]
  exact mapsTo_tri (upper_diag d).1 (upper_diag d').1 ⟨mapsTo_comap_prY m.1.1.1, m.2⟩

theorem proper_L {u} (e : Pt.comap (monomialPullback Λ u 1) '' V = V') :
    IsProper (actLegFactor Λ u 1) (𝔅.X .univ V) (𝔅.X .univ V') ∧ IsProper (actLegFactor Λ u 1) (𝔅.TriangularPart V) (𝔅.TriangularPart V') := by
  have i : Function.Injective (Pt.comap (monomialPullback Λ u 1)) := fun x y h => Pt.ext ((actP_bijective (Λ := Λ) u 1).2.forall.2 (DFunLike.congr_fun h))
  have m (z : Pt p (Hol (MatrixLegDisc Λ N))) : z.comap (actLegFactor Λ u 1) ∈ 𝔅.X .univ V' ↔ z ∈ 𝔅.X .univ V := by
    rw [𝔅.comap_actLegFactor_mem_iff, ← e, i.preimage_image, Set.preimage_univ]
  exact ⟨.of_bijective (actLegFactor_bijective u 1) m, .of_bijective (actLegFactor_bijective u 1) fun z => (m z).and (by rw [Set.mem_preimage, cc, actLegFactor_comp_prY]; rfl)⟩

variable (N) in
structure Data where
  u : Fin N → Fin N → Kˣ
  L : List (Fin N × Fin N × ℤ)
  hY : IsBruhat (twoSidedMulPullback F) (InvertibleLocus F N) (InvertibleLocus F N ∩ Tri F N) (dimY F N) u L
  hX : ∀ {V}, IsCompactApartSubset V → IsBruhat (actMatrixFactor Λ) (𝔅.X .univ V) (𝔅.TriangularPart V) (dimSubLegCount F N) u L

variable (V ε) in
def stdCls : CompactSupportDeRham (𝔅.TriangularPart V) (dimSubLegCount F N) := cls _ _ (𝔅.std V (torusFn ε))
theorem is_std (h : IsCompactApartSubset V) (hε : ∀ k, IsLocallyConstant (ε k)) : RepresentsClass₃ (𝔅.std V (torusFn ε)) (stdCls 𝔅 V ε) :=
  is (𝔅.std_closed h.1 h.2 (isCc_torusFn hε))

namespace Data
variable {𝔅} (D : Data 𝔅 N) (h : IsCompactApartSubset V) (h' : IsCompactApartSubset V')

def X : Res (CompactSupportDeRham (𝔅.X .univ V) (dimSubLegCount F N)) (CompactSupportDeRham (𝔅.TriangularPart V) (dimSubLegCount F N)) (Delta D.u D.L) :=
  (acts_actMatrixFactor 𝔅 h).res (D.hX h) 1 (IsLocallyConstant.const 1)
theorem is_ρ {φ a} (i : RepresentsClass₃ φ a) (g : GG K N) : RepresentsClass₃ (AlexanderSpanierDeRhamCochain.map (actMatrixFactor Λ g.1⁻¹ g.2) φ) ((D.X h).ρ g a) := by
  have := (acts_actMatrixFactor 𝔅 h).is_ρ (D.hX h) 1 (IsLocallyConstant.const 1) i g
  rw [detChar_one, one_smul] at this; exact this
theorem is_τ {φ a} (i : RepresentsClass₃ φ a) (t : TT K N) : RepresentsClass₃ (AlexanderSpanierDeRhamCochain.map (actMatrixFactor Λ (diag t.1⁻¹) (diag t.2)) φ) ((D.X h).τ t a) := by
  have := (acts_actMatrixFactor 𝔅 h).is_τ (D.hX h) 1 (IsLocallyConstant.const 1) i t
  rw [detChar_one, one_smul, ← map_inv] at this; exact this
theorem is_r {φ a} (i : RepresentsClass₃ φ a) : RepresentsClass₃ φ ((D.X h).r a) := Acts.is_r _ _ _ _ i

theorem isHom_L {u} (e : Pt.comap (monomialPullback Λ u 1) '' V = V') :
    (D.X h').IsHom (D.X h) (CompactSupportDeRham.map _ (proper_L 𝔅 e).1) (CompactSupportDeRham.map _ (proper_L 𝔅 e).2) :=
  Acts.isHom _ _ _ _ _ _ _ _ fun g g' => actMatrixFactor_comp_actLegFactor_comm g g' u 1

open Classical in
variable (V) in
def e (J : Proj ε) : AlexanderSpanierDeRhamCochain p (Hol (MatrixLegDisc Λ N)) := if h : IsCompactApartSubset V then ((D.X h).can J (stdCls 𝔅 V ε)).out else 0
theorem is_e (J : Proj ε) : RepresentsClass₃ (D.e V J) ((D.X h).can J (stdCls 𝔅 V ε)) := by rw [e, dif_pos h]; exact is_out _

variable (hε : ∀ k, IsLocallyConstant (ε k)) (J : Proj ε)
include hε

theorem std_eigen : ∀ t ∈ (T0 K N).prod (T0 K N), (D.X h).τ t (stdCls 𝔅 V ε) = torusPairCharacter ε t • stdCls 𝔅 V ε := fun t ht => by
  have u : t.1⁻¹ ∈ T0 K N := (T0 K N).inv_mem ht.1
  have v : t.2 ∈ T0 K N := ht.2
  have := (𝔅.exact_standardClass_diag_action h.1 h.2 (isCc_torusFn hε) t.1⁻¹ t.2).add (𝔅.std_smul h.1 h.2 (isCc_torusFn hε) (torusPairCharacter ε t))
  have e : (fun s => torusFn ε (t.1⁻¹ * s * t.2)) = torusPairCharacter ε t • torusFn ε := funext fun s => by
    rw [mul_right_comm, mul_assoc]
    simp only [torusFn, Pi.smul_apply, Pi.mul_apply, unitFn_mul _ (u _), unitFn_mul _ (v _), Finset.prod_mul_distrib]
    simp [torusPairCharacter, mul_assoc]
  rw [e, sub_add_sub_cancel, vol_eq, vol_eq, borelVolume_eq_one_of_mem _ u, borelVolume_eq_one_of_mem _ v, one_mul, one_smul] at this
  exact ((D.is_τ h (is_std 𝔅 h hε) t).eq_iff ((is_std 𝔅 h hε).smul _)).1 this

theorem std_L {u} (e : Pt.comap (monomialPullback Λ u 1) '' V = V') :
    CompactSupportDeRham.map _ (proper_L 𝔅 e).2 (stdCls 𝔅 V' ε) = vl true (blockProd u)⁻¹ • (D.X h).τ (blockProd u, 1) (stdCls 𝔅 V ε) := by
  subst e
  have := (𝔅.exact_standardClass_legAction h.1 h.2 (isCc_torusFn hε) u).sub (𝔅.exact_standardClass_diag_action h.1 h.2 (isCc_torusFn hε) (blockProd u)⁻¹ 1)
  simp only [mul_one, sub_sub_sub_cancel_right, vol_eq, (vl false).map_one] at this
  exact (((is_std 𝔅 (h.image u) hε).map _).eq_iff ((D.is_τ h (is_std 𝔅 h hε) _).smul _)).1 this

theorem isEigen (st : ∀ u, AreUnits u → Pt.comap (monomialPullback Λ u 1) '' V = V) : 𝔅.IsEigen V ε ((D.X h).lift J (stdCls 𝔅 V ε)).out := by
  refine ⟨(is_out _).1, fun u hu => (((is_out _).map (proper_L 𝔅 (st u hu)).1).eq_iff ((is_out _).smul _)).2 ?_⟩
  have m : blockProd u ∈ T0 K N := fun k => by rw [blockProd, Units.coe_prod, norm_prod]; exact Finset.prod_eq_one fun _ _ => hu _
  rw [(D.isHom_L h h (st u hu)).lift, D.std_L h hε (st u hu), D.std_eigen h hε (blockProd u, 1) ⟨m, one_mem (T0 K N)⟩, borelVolume_eq_one_of_mem _ (inv_mem m), one_smul, map_smul]
  refine congrArg (fun c : ℂ_[p] => c • (D.X h).lift J (stdCls 𝔅 V ε)) ?_
  simp [torusPairCharacter, blockProd, Fintype.prod_prod_type]

theorem isFamily : 𝔅.IsFamily (D.e · J) where
  closed V a b := (D.is_e ⟨a, b⟩ J).1
  compat V a b V' le c := by
    have h : IsCompactApartSubset V := ⟨a, b⟩
    have h' : IsCompactApartSubset V' := ⟨le.trans a, c⟩
    have e : 𝔅.X .univ V' = 𝔅.X .univ V ∩ Pt.comap (prP Λ N) ⁻¹' V' :=
      Set.ext fun z => ⟨fun m => ⟨⟨⟨m.1.1, le m.1.2⟩, m.2⟩, m.1.2⟩, fun m => ⟨⟨m.1.1.1, m.2⟩, m.1.2⟩⟩
    have c1 : ClosedIn (𝔅.X .univ V') (𝔅.X .univ V) := ⟨_, c.isClosed.preimage (Pt.continuous_comap _), e⟩
    have c2 : ClosedIn (𝔅.TriangularPart V') (𝔅.TriangularPart V) := ⟨_, c.isClosed.preimage (Pt.continuous_comap (prP Λ N)), by rw [FarguesFontaineRing.TriangularPart, e]; exact Set.inter_right_comm _ _ _⟩
    have H : (D.X h).IsHom (D.X h') (res _ c1) (res _ c2) := Acts.isHom _ _ _ _ _ _ (.of_closedIn c1) (.of_closedIn c2) fun _ _ => rfl
    rw [((D.is_e h J).res c1).eq_iff (D.is_e h' J), H.can,
      (((is_std 𝔅 h hε).res c2).eq_iff (is_std 𝔅 h' hε)).1 (𝔅.exact_standardClass_sub a b (isCc_torusFn hε) le c)]
  hecke u := by
    obtain ⟨x, hx⟩ := exists_hecke J (J.level.prod J.level) (inc (blockProd u, 1)⁻¹)
    refine ⟨(vl true (blockProd u)⁻¹)⁻¹ • x, fun V a b => ?_⟩
    have h : IsCompactApartSubset V := ⟨a, b⟩
    have i := (D.is_e (h.image u) J).map (proper_L 𝔅 rfl).1
    rw [(D.isHom_L h (h.image u) rfl).can] at i
    refine ((D.is_e h J).eq_iff (RepresentsClass₃.sum _ fun g => (D.is_ρ h i g).smul _)).2 (.trans ?_ (Finsupp.linearCombination_apply ℂ_[p] _))
    rw [map_smul, ← hx (D.X h).smooth _ (Res.can_fixed J _ _), ← Res.can_tor, D.std_L h hε rfl, map_smul, Representation.inv_self_apply, map_smul,
      inv_smul_smul₀ (borelVolume_ne_zero _ _)]
end Data
end ArtinSoluble.L.BerkovichSpaces.Lift
