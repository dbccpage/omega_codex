import Gln.AutomorphicForms.GeneralLinear.BridgeTransfers.ComplexNumbers
import Gln.AutomorphicForms.GeneralLinear.BridgeTransfers.Adelic

open NumberField IsDedekindDomain Filter Topology RamanujanSelberg RamanujanBound.Statement
open scoped Classical

noncomputable section
namespace GeneralLinearForms.AdelicTransferComparison
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.RamanujanBridge.Top GeneralLinearForms.RamanujanBridge.AdelicTransport

structure Cusps : Prop where
  av : AdelicAnalysis.St_avg
  cu : AdelicAnalysis.St_cusp
  ts : ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (φ : G k n → ℂ), RamanujanSelberg.IsCuspForm φ → RamanujanBound.Statement.IsCuspForm φ

variable {E T C : Type} [Field E] [NumberField E] [CommRing T] [CommRing C] [TopologicalSpace T] [TopologicalSpace C]

structure Frame (ι : E → T) (ε : T) (Φ : T ≃+* Ad E) : Prop where
  iso : Iso Φ
  map : ∀ x, Φ (ι x) = algebraMap E _ x
  eps : Φ ε = eps E
def pe (Φ : T ≃+* Ad E) (v : Pl E) : T := Φ.symm (adeleAt v 1)
def ms (Ψ : C ≃+* ℂ) {n : ℕ} (α : Fin n → C) : Multiset ℂ := Finset.univ.val.map fun i => Ψ (α i)

variable {ι : E → T} {ε : T} {Φ : T ≃+* Ad E} {Ψ : C ≃+* ℂ} {n : ℕ}

theorem pe_injective₃ {v w : Pl E} (h : pe Φ v = pe Φ w) : v = w := idem_inj (Φ.symm.injective h)
theorem exists_eq_ms (Ψ : C ≃+* ℂ) {a : Multiset ℂ} (h : a.card = n) : ∃ α : Fin n → C, a = ms Ψ α :=
  let ⟨α, e⟩ := exists_fn h; ⟨fun i => Ψ.symm (α i), by simpa only [ms, RingEquiv.apply_symm_apply] using e⟩

theorem Frame.place (H : Frame ι ε Φ) {e : T} {q : ℕ} : IsPlace e ε q ↔ ∃ v, e = pe Φ v ∧ q = v.asIdeal.absNorm := by
  constructor
  · intro h
    obtain ⟨v, a, b⟩ := (pl_holds₃ E _ _).1 (H.eps ▸ AdelicTransport.place H.iso h)
    exact ⟨v, Φ.eq_symm_apply.2 a, b⟩
  · rintro ⟨v, rfl, rfl⟩
    have := AdelicTransport.place (symm H.iso) ((pl_holds₃ E _ _).2 ⟨v, rfl, rfl⟩)
    rwa [← H.eps, Φ.symm_apply_apply] at this

theorem Frame.small (H : Frame ι ε Φ) (v : Pl E) (x : E) : RamanujanBridge.Small (pe Φ v * ι x) ↔ v.valuation E x < 1 := by
  rw [← small_iff_val, ← AdelicTransport.small H.iso, ← H.map]
  exact Iff.of_eq (congrArg _ ((map_mul Φ _ _).trans (congrArg (· * _) (Φ.apply_symm_apply _))))

theorem back (Φ : T ≃+* Ad E) (Ψ : C ≃+* ℂ) (φ : Mat n T → C) : (fun g : Mat n T => Ψ.symm (Ψ (φ (M Φ.symm (M Φ.symm.symm g))))) = φ :=
  funext fun g => (Ψ.symm_apply_apply _).trans (congrArg φ (s_M Φ g))

theorem isSat_iff (h : Iso Φ) (k : Iso Ψ) (v : Pl E) (φ : Mat n T → C) (α : Fin n → C) :
    (∃ s, s * s = nat v.asIdeal.absNorm ∧ Nonneg s ∧ IsSat (pe Φ v) s φ α) ↔ Sat v (fun g : G E n => Ψ (φ (M Φ.symm g.val))) (ms Ψ α) := by
  refine Iff.trans ?_ ((sat_holds E n v (fun g => Ψ (φ (M Φ.symm g))) _).trans sat_iff)
  constructor
  · rintro ⟨s, s1, s2, p⟩
    have e : Ψ s = _ := (cx_holds₃.2.2 v.asIdeal.absNorm _).1 ⟨by rw [← map_mul, s1, nat_eq, nat_eq, map_natCast], nonneg_map Ψ k.1 s2⟩
    have a := sat (Ψ := Ψ) h s α p
    rwa [e, pe, Φ.apply_symm_apply] at a
  · intro p
    have s := (cx_holds₃.2.2 v.asIdeal.absNorm _).2 rfl
    have a := sat (Ψ := Ψ.symm) (symm h) _ _ p
    rw [back, funext fun i => Ψ.symm_apply_apply (α i)] at a
    exact ⟨_, by rw [← map_mul, s.1, nat_eq, nat_eq, map_natCast], nonneg_map Ψ.symm k.2 s.2, a⟩

variable (c : Cusps) (H : Frame ι ε Φ) (k : Iso Ψ)
def toForm (F : Form C ι) : RamanujanSelberg.Form E where
  n := F.n
  pos := F.pos
  φ g := Ψ (F.φ (M Φ.symm g.val))
  cusp := cusp_of c.av c.cu (φ := fun g => Ψ (F.φ (M Φ.symm g))) (funext H.map ▸ cusp H.iso k ι F.cusp) fun z => by
    obtain ⟨a, h⟩ := F.cen (Φ.symm z.val) (Φ.symm z⁻¹.val) (((mul_iff Φ.symm).2 z.mul_inv).trans (map_one _))
    refine ⟨Ψ a, fun g => Eq.trans (congrArg Ψ ?_) (map_mul Ψ _ _)⟩
    exact (congrArg F.φ ((congrArg _ (adelicScalar_mul_val z g)).trans ((M_mul _ _ _).symm.trans (congrArg (mul · _) (matrixMap_dia _ _))))).trans
      (h _ ((inv_M Φ.symm).2 ((inv_iff _).2 g.isUnit)))

theorem toForm_sat (F : Form C ι) (v : Pl E) (α : Fin F.n → C) : F.Sat (pe Φ v) v.asIdeal.absNorm α ↔ Sat v (toForm c H k F).φ (ms Ψ α) :=
  isSat_iff H.iso k v F.φ α

theorem toForm_surj : Function.Surjective (toForm c H k) := by
  rintro ⟨n, p, φ, h⟩
  obtain ⟨ψ, rfl⟩ : ∃ ψ : Mat n (Ad E) → ℂ, φ = fun g : G E n => ψ g.val :=
    ⟨fun m => if h : IsUnit (Matrix.of m) then φ h.unit else 0, funext fun g => ((dif_pos g.isUnit).trans (congrArg φ (IsUnit.unit_of_val_units _))).symm⟩
  have a := cusp (symm H.iso) (symm k) _ (cu_second_holds E n ψ (c.ts E n _ h))
  rw [funext fun x => Φ.symm_apply_eq.2 (H.map x).symm] at a
  refine ⟨⟨n, p, _, a, fun z z' e => ?_⟩, ?_⟩
  · have e' : Φ z * Φ z' = 1 := ((mul_iff Φ).2 e).trans (map_one _)
    obtain ⟨b, hb⟩ := h.cen (Units.mkOfMulEqOne _ _ e')
    refine ⟨Ψ.symm b, fun g hg => Eq.trans (congrArg Ψ.symm ?_) (map_mul Ψ.symm _ _)⟩
    have u := (inv_iff _).1 ((inv_M Φ).2 hg)
    exact (congrArg ψ (((M_mul Φ _ _).symm.trans (congrArg (mul · _) (matrixMap_dia _ _))).trans (adelicScalar_mul_val (Units.mkOfMulEqOne _ _ e') u.unit).symm)).trans (hb u.unit)
  · have e : (fun g : G E n => Ψ (Ψ.symm (ψ (M Φ.symm.symm (M Φ.symm g.val))))) = fun g : G E n => ψ g.val :=
      funext fun g => (Ψ.apply_symm_apply _).trans (congrArg ψ (M_s Φ _))
    simp only [toForm, e]

variable (Φ Ψ) in
def Same (Y : IsobaricSum₄ C ι) (y : RamanujanSelberg.RealIsobaricSum E) : Prop := ∀ v a (P : C → C), (∀ X, Ψ (P X) = ch a (Ψ X)) → (Y.Sat (pe Φ v) v.asIdeal.absNorm P ↔ y.HasIsobaricSatakeParameters v a)

theorem same (Y : IsobaricSum₄ C ι) (x : Fin Y.r → ℝ) (hx : ∀ i (t : ℝ), 0 < t → Ψ (Y.χ i (Ψ.symm t)) = (t ^ (-x i) : ℝ)) :
    Same Φ Ψ Y ⟨Y.r, fun i => toForm c H k (Y.f i), x⟩ := by
  intro v a P hP
  have e (β : ∀ i, Fin (Y.f i).n → C) (X : C) : Ψ (prod fun i => prod fun j => X + -(β i j * Y.χ i (nat v.asIdeal.absNorm))) =
      ch (∑ i, (ms Ψ (β i)).map fun z : ℂ => z * (q v ^ (-x i) : ℝ)) (Ψ X) := by
    rw [charPolyValue_sum, prod_eq, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ms, charPolyValue_map, prod_eq, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← hx i (q v) (Nat.cast_pos.2 (one_pos.trans (one_lt_norm v))), q, Complex.ofReal_natCast, map_natCast, nat_eq, ← map_mul, ← map_sub, sub_eq_add_neg]
  constructor
  · rintro ⟨β, h1, h2⟩
    exact ⟨fun i => ms Ψ (β i), fun i => (toForm_sat c H k _ v _).1 (h1 i),
      eq_of_ch_eq (Ψ.surjective.forall.2 fun X => (hP X).symm.trans ((congrArg Ψ (h2 X).symm).trans (e β X)))⟩
  · rintro ⟨b, h1, rfl⟩
    choose β hβ using fun i => exists_eq_ms Ψ (h1 i).1
    obtain rfl : b = fun i => ms Ψ (β i) := funext hβ
    exact ⟨β, fun i => (toForm_sat c H k _ v _).2 (h1 i), fun X => Ψ.injective ((e β X).trans (hP X).symm)⟩

include c H k
theorem same_left (Y : IsobaricSum₄ C ι) : ∃ y, Same Φ Ψ Y y := by
  choose x hx using fun i => ((Y.pow i).map Ψ k.1 k.2).rpow
  exact ⟨_, same c H k Y x hx⟩

theorem same_right (y : RamanujanSelberg.RealIsobaricSum E) : ∃ Y : IsobaricSum₄ C ι, Same Φ Ψ Y y := by
  obtain ⟨r, f, x⟩ := y
  choose F hF using fun i => toForm_surj c H k (f i)
  obtain rfl : _ = f := funext hF
  refine ⟨_, same c H k ⟨r, F, _, fun i => (isPower_rpow (x i)).map Ψ.symm k.2 k.1⟩ x fun i t _ => ?_⟩
  simp

end GeneralLinearForms.AdelicTransferComparison
