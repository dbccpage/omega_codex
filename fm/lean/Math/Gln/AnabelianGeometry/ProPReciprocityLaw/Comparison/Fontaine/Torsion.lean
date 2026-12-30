import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Reduction
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.PeriodSteps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Periods.Points

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine
open Matrix MumfordTateTateForms.LG Family

variable {K₀ : IntermediateField ℚ ℂ} {n g p k : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {ι : ℂ →+* ℂ_[p]}
  {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {y : Fin n → ℂ} {Z : LevelRing.Lin n g} {F : ThetaLaw ℂ_[p] g}
  {U : Φ.ι → MvPowerSeries (Fin g) ℂ_[p]} {m m' : Fin (g + g) → ℤ} {s t : Fin (g + g) → ℤ_[p]}

theorem isRootSystem_weilRoot (ι : ℂ →+* ℂ_[p]) (hp : p ≠ 2) :
    IsRootSystem fun k => ι (weilRoot (p ^ k)) := fun k =>
  ⟨(isPrimitiveRoot_weilRoot (Nat.Prime.odd_of_ne_two Fact.out hp).pow).map_of_injective ι.injective,
    by rw [← map_pow, pow_succ, weilRoot_mul_pow (NeZero.ne p)]⟩

theorem Labels.weilRoot_zpow (hp : p ≠ 2) (h : Labels k m s) (h' : Labels k m' t) :
    weilRoot (p ^ k) ^ (m ⬝ᵥ riemannForm ℤ g *ᵥ m') =
      weilRoot (p ^ k) ^ (PadicInt.toZModPow k (s ⬝ᵥ riemannForm ℤ_[p] g *ᵥ t)).val := by
  have cast : (riemannForm ℤ g).map Int.cast = riemannForm ℤ_[p] g := by
    simp [riemannForm, ← submatrix_map, fromBlocks_map, Matrix.map_neg]
  have root := isPrimitiveRoot_weilRoot ((Nat.Prime.odd_of_ne_two Fact.out hp).pow (n := k))
  rw [← cast, ← h.dotProduct (h'.mulVec _), ← zpow_natCast, ZMod.val_intCast, Int.emod_def,
    zpow_sub₀ (root.ne_zero (NeZero.ne _)), _root_.zpow_mul, root.zpow_eq_one, _root_.one_zpow, div_one]

variable (Φ ι r y) in
def tatePoint (k : ℕ) (t : Fin (g + g) → ℤ_[p]) : Fin g → ℂ_[p] :=
  formalPoint Φ ι r y (divisionPoint (p ^ k) Φ y (exists_labels k t).choose)

variable (G : IsGoodFibre Φ ι r y Z) (hF : IsModel Φ ι r y F U)

include G in
theorem Labels.tatePoint_eq (h : Labels k m t) :
    tatePoint Φ ι r y k t = formalPoint Φ ι r y (divisionPoint (p ^ k) Φ y m) :=
  (divisionPoint_congr G (NeZero.ne _) fun i => (h i).trans ((exists_labels k t).choose_spec i).symm).2

def formalSubgroup : AddSubgroup (Fin g → ℂ) where
  carrier := {u | IsFormal Φ ι r y u}
  zero_mem' := isFormal_origin G
  add_mem' hu hv := (hF.add _ _ hu hv).1
  neg_mem' hu := by simpa using (hF.add _ _ (isFormal_origin G) hu).2.1

def connectedPart : Submodule ℤ_[p] (Fin (g + g) → ℤ_[p]) where
  carrier := {t | ∀ k, ∃ m, Labels k m t ∧ divisionPoint (p ^ k) Φ y m ∈ formalSubgroup G hF}
  zero_mem' _ := ⟨0, labels_zero, by simp⟩
  add_mem' hs ht k := by
    obtain ⟨m, h, hm⟩ := hs k
    obtain ⟨m', h', hm'⟩ := ht k
    exact ⟨_, h.add h', by rw [map_add]; exact add_mem hm hm'⟩
  smul_mem' c t ht k := by
    obtain ⟨m, h, hm⟩ := ht k
    exact ⟨_, h.smul c, by rw [map_nsmul]; exact nsmul_mem hm _⟩

def connectedTorsion : Torsion (fun k => ι (weilRoot (p ^ k))) F where
  T := connectedPart G hF
  point k t := tatePoint Φ ι r y k t
  norm_lt k t := by
    obtain ⟨m, h, hm⟩ := t.2 k
    exact h.tatePoint_eq G ▸ (hF.ratio_eq _ hm).1
  point_zero t := by
    have h : Labels 0 0 t.1 := fun _ => Subsingleton.elim (α := ZMod 1) _ _
    rw [h.tatePoint_eq G, map_zero, formalPoint_origin G]
  point_succ k t := by
    obtain ⟨m, h⟩ := exists_labels (k + 1) t.1
    have h' : Labels (k + 1) (p • m) (p • t).1 := fun i => by simp [h i]
    rw [h'.tatePoint_eq G, h.of_succ.tatePoint_eq G, pow_succ, divisionPoint_mul (NeZero.ne p)]
  point_add k s t := by
    obtain ⟨m, h, hm⟩ := s.2 k
    obtain ⟨m', h', hm'⟩ := t.2 k
    rw [Submodule.coe_add, (h.add h').tatePoint_eq G, h.tatePoint_eq G, h'.tatePoint_eq G, map_add]
    exact (hF.add _ _ hm hm').2.2.1
  weil k s t := by
    obtain ⟨m, h, hm⟩ := s.2 k
    obtain ⟨m', h', hm'⟩ := t.2 k
    obtain ⟨x, hx⟩ : ∃ x : ℤ × ℤ →+ Fin g → ℂ,
        ∀ v, x v = v.1 • divisionPoint (p ^ k) Φ y m + v.2 • divisionPoint (p ^ k) Φ y m' :=
      ⟨(zmultiplesHom _ _).coprod (zmultiplesHom _ _), fun _ => rfl⟩
    have formal (v) : x v ∈ formalSubgroup G hF := hx v ▸ add_mem (zsmul_mem hm _) (zsmul_mem hm' _)
    have point (v : ℤ × ℤ) :
        tatePoint Φ ι r y k (v.1 • s + v.2 • t).1 = formalPoint Φ ι r y (x v) :=
      (((h.zsmul v.1).add (h'.zsmul v.2)).tatePoint_eq G).trans
        (by rw [map_add, map_zsmul, map_zsmul, hx])
    refine ⟨fun v => ι (form Φ r y none (x v)), fun v => (map_ne_zero ι).2 (formal v).1,
      by simp [G.form_zero], fun v w => ?_, ?_⟩
    · simp only [point, map_add, map_sub]
      exact (hF.add _ _ (formal v) (formal w)).2.2.2
    · simp only [hx, ← Nat.cast_pow, natCast_zsmul, one_smul, zero_smul, add_zero, zero_add,
        ← map_pow, ← map_mul, ← h.weilRoot_zpow G.ne_two h']
      rw [form_weil G (NeZero.ne _)]

include G hF in
theorem log_divisionPoint {N : ℕ} (hN : N ≠ 0) (h : IsFormal Φ ι r y (divisionPoint N Φ y m))
    (a : Fin g) : evalAt (formalPoint Φ ι r y (divisionPoint N Φ y m)) (F.log a) = 0 := by
  have ring : integers (p := p) ⊤ = Periods.unitBall ℂ_[p] := Subring.ext fun _ => and_iff_right trivial
  have law : F.IsOver (Periods.unitBall ℂ_[p]) := ring ▸ hF.isOver_top
  let log : formalSubgroup G hF →+ ℂ_[p] :=
    .mk' (fun u => evalAt (formalPoint Φ ι r y u) (F.log a)) fun u v => by
      rw [AddSubgroup.coe_add, funext (hF.add _ _ u.2 v.2).2.2.1]
      exact Periods.formalLog_addAt law p (hF.ratio_eq _ u.2).1 (hF.ratio_eq _ v.2).1 a
  have period := (divisionPoint_congr (m := 0) (m' := N • m) G hN (by simp)).2
  rw [map_nsmul, map_zero] at period
  have : log (N • ⟨_, h⟩) = log 0 := congrArg (evalAt · (F.log a)) period
  rw [map_nsmul, map_zero, nsmul_eq_mul] at this
  exact (mul_eq_zero.1 this).resolve_left (by simpa)

end MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine
