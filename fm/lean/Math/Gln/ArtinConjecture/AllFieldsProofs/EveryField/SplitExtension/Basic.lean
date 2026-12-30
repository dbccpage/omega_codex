import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.EigenvarietyDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.RealTowers
import Gln.ArtinConjecture.AllFields.EveryField.BaseField
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SplitExtensionConditions
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.EF ArtinAllFields.Gal
open ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinAllFields.EF.RankInduction₂ (WildPrime)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {F' : LimitField p}

theorem eq_one_of_span {n : ℕ} {R G : Type} [CommRing R] [Monoid G] (K : Set G) (Γ : Set G) (r : G → Mat n R)
    (l : Γ ⊆ K) (mul : ∀ g ∈ K, r (1 * g) = r 1 * r g) (span : Submodule.span R (r '' Γ) = ⊤) : r 1 = 1 := by
  have key : ∀ X ∈ Submodule.span R (r '' Γ), r 1 * X = X := fun X hX => by
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      simpa using (mul g (l hg)).symm
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, hx, hy]
    | smul a x _ hx => rw [mul_smul_comm, hx]
  simpa using key 1 (by rw [span]; exact Submodule.mem_top)

theorem fld_shift (h : D.IsExt F') {g γ : 𝔾 p} (hγ : γ ∈ D.F) : D.B.fld F' (g * γ) = D.𝒦 g := by
  refine congrArg IntermediateField.fixedField (Subgroup.ext fun s => ?_)
  show D.B.dec (g * γ) s ∈ F' ↔ D.B.dec g s ∈ D.F
  have e : D.B.dec (g * γ) s = γ⁻¹ * D.B.dec g s * γ := by simp [Base.dec_apply, mul_assoc]
  have c : γ⁻¹ * D.B.dec g s * γ ∈ D.F ↔ D.B.dec g s ∈ D.F :=
    ⟨fun m => by simpa [mul_assoc] using mul_mem (mul_mem hγ m) (D.F.inv_mem hγ),
      fun m => mul_mem (mul_mem (D.F.inv_mem hγ) m) hγ⟩
  exact ⟨fun m => c.1 (e ▸ h.le m), fun m => h.split _ _ (e ▸ c.2 m)⟩

theorem moves_shift {g γ : 𝔾 p} (hγ : γ ∈ D.K.G) : D.Moves (g * γ) ↔ D.Moves g := by
  unfold Const.Moves
  rw [map_mul, D.sgn_F γ (D.K_le_F hγ), mul_one, mul_mem_cancel_right (D.E_eq ▸ D.K.le hγ : γ ∈ D.B.LimitFieldOfE),
    mul_mem_cancel_right (D.k_le_E₀ (D.K_le_k hγ) : γ ∈ D.B.E₀)]

variable (h : D.IsExt F')

theorem split_mem {w : Place p} (hw : w ∈ pPlaces p) {x : 𝔾 p} (hd : x ∈ w.D) (hK : x ∈ D.K.G) : x ∈ (D.extend h).K.G := by
  obtain ⟨g, -, rfl⟩ := D.B.exists_place hw
  obtain ⟨s, rfl⟩ := D.B.mem_D.1 hd
  exact ⟨hK, h.split g s (D.K_le_F hK)⟩

variable {h} (v : (D.extend h).K.Prime)

def old : D.K.Prime := D.K.prime v.place
def placeTransporter : 𝔾 p := D.K.mover v.place

theorem mov_mem_galoisGroup : placeTransporter v ∈ D.K.G := D.K.mover_mem _
theorem mov_smul_place : placeTransporter v • v.place = (old v).place := D.K.mover_smul _

variable {v}

theorem wild_basePrime (hv : Wild v) : Wild (old v) := by
  unfold Wild; rw [← mov_smul_place]; exact Place.smul_mem_pPlaces.2 hv

theorem basePrime_place_mem_V_iff : (old v).place ∈ D.V ↔ v.place ∈ D.V :=
  ⟨fun m => by simpa [← mov_smul_place] using D.isStable_V _ (D.F.inv_mem (D.K_le_F (mov_mem_galoisGroup v))) _ m,
    fun m => mov_smul_place v ▸ D.isStable_V _ (D.K_le_F (mov_mem_galoisGroup v)) _ m⟩

theorem up_basePrime (hv : Wild v) : up (old v) = up v := by
  obtain ⟨g, -, e⟩ := D.B.exists_place (w := v.place) hv
  have e' : D.B.place (g * (placeTransporter v)⁻¹) = (old v).place := by rw [D.B.place_mul, inv_inv, e, mov_smul_place]
  unfold up
  simp only [decide_eq_decide]
  rw [← e', ← e, D.place_mem_P, D.place_mem_P]
  exact mul_mem_cancel_right (D.E.E.inv_mem (D.K.le (mov_mem_galoisGroup v)))

theorem conj_mem_basePrime_decomposition {x : 𝔾 p} (m : x ∈ (D.extend h).K.G) (d : x ∈ v.place.D) :
    placeTransporter v * x * (placeTransporter v)⁻¹ ∈ (old v).place.D ∧ placeTransporter v * x * (placeTransporter v)⁻¹ ∈ D.K.G := by
  refine ⟨?_, mul_mem (mul_mem (mov_mem_galoisGroup v) m.1) (inv_mem (mov_mem_galoisGroup v))⟩
  rw [← mov_smul_place, Place.mem_D_smul]
  simpa [mul_assoc] using d

theorem conj_mem_new (hv : Wild v) {y : 𝔾 p} (m : y ∈ D.K.G) (d : y ∈ (old v).place.D) :
    (placeTransporter v)⁻¹ * y * placeTransporter v ∈ v.place.D ∧ (placeTransporter v)⁻¹ * y * placeTransporter v ∈ (D.extend h).K.G := by
  rw [← mov_smul_place, Place.mem_D_smul] at d
  exact ⟨d, split_mem h hv d (mul_mem (mul_mem (inv_mem (mov_mem_galoisGroup v)) m) (mov_mem_galoisGroup v))⟩

def conjDec (hv : Wild v) : Dec v ≃ₜ* Dec (old v) where
  toFun x := ⟨⟨placeTransporter v * x.1.1 * (placeTransporter v)⁻¹, (conj_mem_basePrime_decomposition x.1.2 x.2).2⟩, (conj_mem_basePrime_decomposition x.1.2 x.2).1⟩
  invFun y := ⟨⟨(placeTransporter v)⁻¹ * y.1.1 * placeTransporter v, (conj_mem_new hv y.1.2 y.2).2⟩, (conj_mem_new hv y.1.2 y.2).1⟩
  left_inv x := Subtype.ext (Subtype.ext (by simp [mul_assoc]))
  right_inv y := Subtype.ext (Subtype.ext (by simp [mul_assoc]))
  map_mul' a b := Subtype.ext (Subtype.ext (by simp [mul_assoc]))
  continuous_toFun := (((IsTopologicalGroup.continuous_conj (placeTransporter v)).comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
  continuous_invFun := ((((continuous_const_mul _).comp
    (continuous_subtype_val.comp continuous_subtype_val)).mul continuous_const).subtype_mk _).subtype_mk _

theorem coe_conjDec (hv : Wild v) (x : Dec v) : (conjDec hv x).1.1 = placeTransporter v * x.1.1 * (placeTransporter v)⁻¹ := rfl
theorem coe_conjDec_symm (hv : Wild v) (y : Dec (old v)) : ((conjDec hv).symm y).1.1 = (placeTransporter v)⁻¹ * y.1.1 * placeTransporter v := rfl

theorem ε_conjDec (hv : Wild v) (x : Dec v) : D.K.ε (conjDec hv x).1 = (D.extend h).K.ε x.1 := by
  show eps p (placeTransporter v * x.1.1 * (placeTransporter v)⁻¹) = eps p x.1.1
  simp

theorem mem_I_conjDec (hv : Wild v) (x : Dec v) (m : x.1.1 ∈ v.place.I) : (conjDec hv x).1.1 ∈ (old v).place.I := by
  rw [← mov_smul_place, Place.mem_I_smul, coe_conjDec]
  simpa [mul_assoc] using m

theorem tors_conjDec (hv : Wild v) (x : Dec v) (m : x.1 ∈ Tors v) : (conjDec hv x).1 ∈ Tors (old v) := by
  refine ⟨(conjDec hv x).2, ?_⟩
  obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.1 m.2
  have hL : ∀ z ∈ v.D, placeTransporter v * z * (placeTransporter v)⁻¹ ∈ (old v).D := fun z hz => conj_mem_basePrime_decomposition hz.2 hz.1
  have hx : x.1.1 ∈ v.D := ⟨x.2, x.1.2⟩
  have hy : (conjDec hv x).1.1 ∈ (old v).D := hL _ hx
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, ?_⟩
  simp only [cl, dif_pos hx] at e
  simp only [cl, dif_pos hy]
  rw [← map_pow] at e ⊢
  refine (QuotientGroup.eq_one_iff _).2 ?_
  have := conj_mem_clKer_of (S := Set.univ) (T := Set.univ) (placeTransporter v) hL (fun w _ => Set.mem_univ w) _
    ((QuotientGroup.eq_one_iff _).1 e)
  convert this using 1
  exact Subtype.ext ((congrArg (· ^ k) (coe_conjDec hv x)).trans conj_pow)

theorem conj_shift {n : ℕ} {ι : Type} (hv : Wild v) {q : 𝔾 p → Mat n (PadicAlgCl p)}
    (mul : ∀ a ∈ D.K.G, ∀ b ∈ D.K.G, q (a * b) = q a * q b) (one : q 1 = 1) (e : ι → Dec v) (V : ι → Mat n (PadicAlgCl p))
    (c : Conj (fun s => q (conjDec hv (e s)).1.1) V) : Conj (fun s => q (e s).1.1) V := by
  obtain ⟨M, u, c⟩ := c
  have hγ := mov_mem_galoisGroup v
  have hγ' : (placeTransporter v)⁻¹ ∈ D.K.G := inv_mem hγ
  have o : q (placeTransporter v)⁻¹ * q (placeTransporter v) = 1 := by rw [← mul _ hγ' _ hγ, inv_mul_cancel, one]
  refine ⟨q (placeTransporter v)⁻¹ * M, (IsUnit.of_mul_eq_one _ o).mul u, fun s => ?_⟩
  have hy := (conjDec hv (e s)).1.2
  calc q (e s).1.1 * (q (placeTransporter v)⁻¹ * M) = q ((e s).1.1 * (placeTransporter v)⁻¹) * M := by rw [mul _ (e s).1.2.1 _ hγ', mul_assoc]
    _ = q ((placeTransporter v)⁻¹ * (conjDec hv (e s)).1.1) * M := by rw [coe_conjDec]; simp [mul_assoc]
    _ = q (placeTransporter v)⁻¹ * (q (conjDec hv (e s)).1.1 * M) := by rw [mul _ hγ' _ hy, mul_assoc]
    _ = q (placeTransporter v)⁻¹ * M * V s := by rw [c s, mul_assoc]

theorem isTriQ_conjDec {n : ℕ} (hv : Wild v) {c : Dec (old v) → Mat n (PadicAlgCl p)} (hc : IsTriQ c) :
    IsTriQ fun x => c (conjDec hv x) where
  tri x i k o := hc.tri _ i k (by rwa [up_basePrime hv])
  tors x t i := hc.tors _ (tors_conjDec hv x t) i
  mul a b := by simp only [map_mul]; exact hc.mul _ _
  cont := hc.cont.comp (conjDec hv).continuous
  res x := hc.res _
  avoids i k ne := by
    obtain ⟨g, hg⟩ := hc.avoids ne
    refine ⟨(conjDec hv).symm g, ?_⟩
    rw [← ε_conjDec hv, ContinuousMulEquiv.apply_symm_apply]
    exact hg

set_option maxHeartbeats 1000000 in
theorem extend {T T' : Finset ℕ} {𝒦 : PField p} {V : PadicAbsoluteGaloisGroup₂ p → Mat (2 * D.b) (PadicAlgCl p)}
    {r : 𝔾 p → Mat (2 * D.b) (PadicAlgCl p)} (f : Fits D 𝒦 V r) (G : Guards D T T') (h : D.IsExt F')
    (s : Steps T T' D.F F') : Fits (D.extend h) 𝒦 V r := by
  have mul : ∀ a ∈ D.K.G, ∀ b ∈ D.K.G, r (a * b) = r a * r b := fun a ha b hb => f.rep.mul ⟨a, ha⟩ ⟨b, hb⟩
  have one : r 1 = 1 := eq_one_of_span (D.K.G : Set (𝔾 p)) (D.Γ : Set (𝔾 p)) r D.Γ_le_K
    (fun g hg => mul 1 D.K.G.one_mem g hg) f.span
  refine ⟨⟨fun a b => mul _ a.2.1 _ b.2.1, ?_, fun g => f.rep.res ⟨g.1, g.2.1⟩⟩,
    fun w hw g hg => f.unr w hw g ⟨hg.1, hg.2.1⟩, ?_, ?_, ?_⟩
  · exact f.rep.cont.comp (continuous_subtype_val.subtype_mk fun g : (D.extend h).K.G => g.2.1)
  · have a : Further D T T' (D.extend h) := ⟨F', h, s, rfl⟩
    rw [a.image G mul (isClosed_eq f.rep.cont continuous_const) f.unr]
    exact f.span
  · intro v
    have hv : Wild v.1.1 := v.1.2
    obtain ⟨c, hc, cc, hw⟩ := f.ord ⟨⟨old v.1.1, wild_basePrime hv⟩, fun m => v.2 ((basePrime_place_mem_V_iff (v := v.1.1)).1 m)⟩
    refine ⟨fun x => c (conjDec hv x), isTriQ_conjDec hv hc, ?_, fun x m i => ?_⟩
    · obtain ⟨M, u, cc⟩ := cc
      exact conj_shift hv mul one id _ ⟨M, u, fun x => cc (conjDec hv x)⟩
    · refine (hw _ (mem_I_conjDec hv x m) i).trans ?_
      rw [ε_conjDec hv x, up_basePrime hv]
  · obtain ⟨Y, ⟨U⟩, H⟩ := f.deep
    let o : InV (D.extend h) → InV D := fun v => ⟨⟨old v.1.1, wild_basePrime v.1.2⟩, basePrime_place_mem_V_iff.2 v.2⟩
    refine ⟨Y, ⟨⟨fun v => (U.e (o v)).trans (conjDec v.1.2).symm, fun v => ?_, fun v => ?_,
      fun g hg γ hγ => U.stable g hg γ (h.le hγ), id⟩⟩, fun U' v => ?_⟩
    · obtain ⟨g, ep, mv, ek, ed⟩ := U.pin (o v)
      refine ⟨g * placeTransporter v.1.1, ?_, (moves_shift (mov_mem_galoisGroup _)).2 mv, (fld_shift h (D.K_le_F (mov_mem_galoisGroup _))).trans ek, fun t => ?_⟩
      · show D.B.place (g * placeTransporter v.1.1) = v.1.1.place
        rw [D.B.place_mul, ep, inv_smul_eq_iff]
        exact (mov_smul_place _).symm
      · show (placeTransporter v.1.1)⁻¹ * (U.e (o v) t).1.1 * placeTransporter v.1.1 = D.B.dec (g * placeTransporter v.1.1) t
        rw [ed t]; simp [Base.dec_apply, mul_assoc]
    · obtain ⟨g, hg, ed⟩ := U.mem (o v)
      refine ⟨g * placeTransporter v.1.1, U.stable g hg _ (D.K_le_F (mov_mem_galoisGroup _)), fun t => ?_⟩
      show (placeTransporter v.1.1)⁻¹ * (U.e (o v) t).1.1 * placeTransporter v.1.1 = D.B.dec (g * placeTransporter v.1.1) t
      rw [ed t]; simp [Base.dec_apply, mul_assoc]
    · classical
      let E := Function.update U.e (o v) ((U'.e v).trans (conjDec v.1.2))
      have pin : ∀ u, IsPin D (E u) := fun u => by
        by_cases hu : u = o v
        · subst hu
          obtain ⟨g, ep, mv, ek, ed⟩ := U'.pin v
          have hm := mov_mem_galoisGroup v.1.1
          refine ⟨g * (placeTransporter v.1.1)⁻¹, ?_, (moves_shift (inv_mem hm)).2 mv, ?_, fun t => ?_⟩
          · show D.B.place (g * (placeTransporter v.1.1)⁻¹) = (old v.1.1).place
            rw [D.B.place_mul, inv_inv, ep]
            exact mov_smul_place _
          · refine (fld_shift h (g := g * (placeTransporter v.1.1)⁻¹) (D.K_le_F hm)).symm.trans ?_
            rw [inv_mul_cancel_right]; exact ek
          · simp only [E, Function.update_self]
            show placeTransporter v.1.1 * (U'.e v t).1.1 * (placeTransporter v.1.1)⁻¹ = _
            rw [ed t]; simp [Base.dec_apply, mul_assoc]
        · simp only [E, Function.update_of_ne hu]; exact U.pin u
      have mem : ∀ u, ∃ g ∈ Y, ∀ t, (E u t).1.1 = D.B.dec g t := fun u => by
        by_cases hu : u = o v
        · subst hu
          obtain ⟨g, hg, ed⟩ := U'.mem v
          refine ⟨g * (placeTransporter v.1.1)⁻¹, U.stable g hg _ (D.F.inv_mem (D.K_le_F (mov_mem_galoisGroup _))), fun t => ?_⟩
          simp only [E, Function.update_self]
          show placeTransporter v.1.1 * (U'.e v t).1.1 * (placeTransporter v.1.1)⁻¹ = _
          rw [ed t]; simp [Base.dec_apply, mul_assoc]
        · simp only [E, Function.update_of_ne hu]; exact U.mem u
      have c := H ⟨E, pin, mem, U.stable, U.π⟩ (o v)
      simp only [E, Function.update_self, EveryFieldAutomorphy.side, o, up_basePrime v.1.2] at c
      by_cases hb : up v.1.1
      · simp only [hb, if_true] at c
        simp only [EveryFieldAutomorphy.side, hb, if_true]
        exact conj_shift v.1.2 mul one (fun t => U'.e v t) _ c
      · simp only [hb, Bool.false_eq_true, if_false] at c
        simp only [EveryFieldAutomorphy.side, hb, Bool.false_eq_true, if_false]
        refine conj_shift (q := fun a => (r a⁻¹).transpose) v.1.2 (fun a ha b hb => ?_) ?_ (fun t => U'.e v t) _ c
        · rw [mul_inv_rev, mul _ (inv_mem hb) _ (inv_mem ha), Matrix.transpose_mul]
        · rw [inv_one, one, Matrix.transpose_one]

end ArtinAllFieldsProofs.SplitExtensionConditions
