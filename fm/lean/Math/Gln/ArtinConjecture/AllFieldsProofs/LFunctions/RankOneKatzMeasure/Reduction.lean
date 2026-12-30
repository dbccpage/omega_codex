import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.Statement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Cochains
set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsProofs.C
open ArtinSoluble ArtinSoluble.Z ArtinSoluble.C Iwasawa System Filter MatRep

structure Nodes : Prop where
  meas : TrivMeas
  ev : TrivEv
  norm : TrivNorm
  pole : RankOneKatzPole
  ext : RankOneArtinFormalism
  fe : KatzFunctionalEquationRankOne

variable {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {E : ImagQuad p} {K L : LimitField p} {S T : Set (Place p)}
  {π π₁ : ℕ → Form} {W : Type} [CommRing W]

theorem Triv.seq1 (h : Triv B K π) (hS : IsLevel K S) : Seq1 B K π S :=
  ⟨h.le, h.field, hS, h.eventuallyIsPadicAvatar.mono fun _ a => a.rank⟩

variable {x : W →+* Ultra ℂ_[p]} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ}

theorem Triv.isMeas_trivial_rank_one (n : Nodes) (h : Triv B K π) (z : RankOneKatzMeasure B) (c : IsCoeff x) (hS : IsLevel K S) :
    B.IsMeas star π S x 1 (toCl K.toSubgroup S) (theta B star π x 1 S) := by
  convert n.meas (ω := 1) h z c hS fun _ _ _ _ => rfl using 1
  ext; simp

variable [CA.IsCNL W] [PComplete p W] [Algebra ℤ_[p] W]

theorem zeta_theta1 (n : Nodes) [Algebra W (Ultra ℂ_[p])] (hp : p ≠ 2) (z : RankOneKatzMeasure B) (H : Zeta.HasCochains (.katz B star)) (f : Fits B star E)
    (c : IsCoeff (algebraMap W (Ultra ℂ_[p]))) (hK : K ≤ E.E) {π : LimitField p → ℕ → Form} (h : ∀ L ≤ K, Triv B L (π L)) :
    Zeta E K (Ultra ℂ_[p]) fun L => theta B star (π L) (algebraMap W _) (1 : L.toSubgroup →ₜ* _) where
  odd := hp
  le := hK
  sys L hL T hT w hw φ hφ := .of_eq (by rw [n.norm (h L hL) z c hT (fun _ _ _ _ => rfl) hw hφ (one_pow 2)]; simp)
  pole L hL T hT := n.pole H f c.inj c.lt c.consts z ((Triv.seq1 (h L hL) hT)) (h L hL).eventuallyIsPadicAvatar (Triv.isMeas_trivial_rank_one n (h L hL) z c hT)
  artin L hL M hM T χ ψ a b e := by
    have t := h L hL
    have t' := h M (le_trans hM hL)
    have s := Triv.seq1 t a.level
    have s' := Triv.seq1 t' (a.level.mono hM)
    obtain ⟨u, u4, -, hu⟩ := n.ext z s s' hM star
    obtain ⟨v, hv⟩ := c.root hp u4
    refine ((associated_unit_mul_right _ _ (v⁻¹.isUnit.map (algebraMap W _))).map _).trans (.of_eq (artin_of_values b _ (fun χ a => ?_) a))
    obtain ⟨χ', e1, e2⟩ := a.finCh (W := W)
    choose ψ' e3 _ using fun i : ℕ => (b.pow i).finCh (W := W)
    have up' : ∀ (ψ : FiniteOrderCharacter p (Cl L.toSubgroup T)) g, up ψ.pull g = ψ.u (toCl _ T g) := fun _ _ => rfl
    have := (hu _ _ T 1 _ s s' χ'.isFinChar.isSeqChar).2 (t.eventuallyIsPadicAvatar.mono fun _ a => a.rank) (t.isBC t' hM) (Fin (orderOf ψ))
      (fun i => (ψ' i).pull) (by simpa using b.relIndex e) (fun _ => FiniteOrderCharacter.isFinChar _)
      (fun i g => (algebraMap _ (Ultra ℂ_[p])).injective ((up' _ _).trans (by simp [e3, (e (incl hM g)).1 g.2])))
      fun i j k => Fin.ext (pow_injOn_Iio_orderOf i.2 j.2 (MonoidHom.ext fun g => Units.ext (by
        simp only [← e3, ← up'] at k ⊢; rw [k])))
    simp only [up', e1, e3, pow_one, ← hv] at this
    rw [map_mul, AlgHom.commutes, e2, FiniteOrderCharacter.ev_push, n.ev t' z c s'.level fun _ _ _ _ => rfl, map_units_inv,
      inv_mul_eq_iff_eq_mul₀ (v.isUnit.map _).ne_zero, Finset.prod_range]
    refine .trans (congrArg _ (funext fun g => by simp [e1]; rfl)) (this.trans (congrArg _ (Finset.prod_congr rfl fun i _ => ?_)))
    obtain ⟨ν, e1, e2⟩ := (a.mul (b.pow i)).finCh (W := W)
    rw [e2, n.ev t z c a.level fun _ _ _ _ => rfl]; simp [e1]

theorem Chain.quadratic1 (n : Nodes) (ch : Chain K.toSubgroup S T) (hp : p ≠ 2) (hK : K ≤ E.E) (h : Triv B K π) (z : RankOneKatzMeasure B) (c : IsCoeff x)
    (sq : ∀ g, ω g ^ 2 = 1) (hω : UnrOut S ω) (a : Associated (theta B star π x ω T) (xiTw W E K T (toW W ω))) :
    Associated (theta B star π x ω S) (xiTw W E K S (toW W ω)) := by
  induction ch with
  | refl => exact a
  | @step S T hS w hw φ hφ l hl _ ih =>
    have hT := hS.union (w.isPrimeSet_prime K)
    have := zpFinite hS
    have := zpFinite hT
    let ρ := fun S => (ofChar (universalChar W K.toSubgroup S)).twist ((Units.map (algebraMap W _).toMonoidHom).comp (toW W ω))
    have rep : ∀ {S}, IsLevel K.toSubgroup S → UnrOut S ω → (ρ S).IsRep (Iwasawa W (Cl K.toSubgroup S)) S := isRep_sign W sq
    have ap : ∀ S g i j, ρ S g i j = algebraMap W _ (algebraMap ℤ_[p] W (ω g)) * of W (toCl _ S g) := fun S g i j => by
      simp only [ρ, twist_apply, Matrix.smul_apply, ofChar_apply]; rfl
    have hω' := hω.mono (Set.subset_union_left (t := w.prime K))
    have := local_push (W := W) (Cl.map (le_refl K.toSubgroup) (Set.subset_union_left (s := S) (t := w.prime K)))
    have e := (rep hT hω').selmerDetIdeal_map (.xi hK hT) (lower K.toSubgroup W (Set.subset_union_left (s := S))).toRingHom
      (lower K.toSubgroup W (Set.subset_union_left (s := S))).toRingHom fun _ => rfl
    rw [show (ρ (S ∪ w.prime K)).map (lower K.toSubgroup W Set.subset_union_left).toRingHom = ρ S from MonoidHom.ext fun g => Matrix.ext fun _ _ => by simp [ap],
      ← (rep hT hω').span_selDet (.xi hK hT), Ideal.map_span, Set.image_singleton,
      ← ((rep hS hω).mono Set.subset_union_left).span_selDet (.xi hK hT), Selmer.span_Xi_insert hp hK hS (rep hS hω) hw hφ] at e
    have b := ((ih hω' a).map (lower K.toSubgroup W Set.subset_union_left)).trans (Fitting.associated_of_span_eq e.symm)
    rw [n.norm h z c hS hω hw hφ (sq φ), show (1 - ρ S φ).det = 1 - algebraMap W _ (algebraMap ℤ_[p] W (ω φ)) * of W (toCl _ S φ) by simp [ap]] at b
    have pr := isPrimitive_aeval (A := W) (g := toCl _ S φ) (fun h => hl (l.toMonoidHom.isOfFinOrder h).eq_one')
      (P := 1 - .C (algebraMap ℤ_[p] W (ω φ)) * .X) fun e => by simpa using congrArg (Polynomial.eval 0) e
    rw [map_sub, map_one, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at pr
    exact cancel_assoc pr.mem_nonZeroDivisors b

variable (B) in
structure ImportsOrd1 : Prop where
  odd : p ≠ 2
  z : RankOneKatzMeasure B
  cochains : ∀ star, Zeta.HasCochains (.katz B star)
  fe : KatzFE B
  nodes : Nodes

theorem ImportsOrd1.main (I : ImportsOrd1 B) (f : Fits B star E) (c : IsCoeff x) (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1)
    (h : Triv B K π) (hS : IsLevel K S) : Associated (theta B star π x 1 S) (xi W E K S) := by
  let _ := x.toAlgebra
  have : FaithfulSMul W (Ultra ℂ_[p]) := (faithfulSMul_iff_algebraMap_injective _ _).2 c.inj
  have hK : K ≤ E.E := fun g hg => (f.field g).2 (h.le g hg)
  have : ∀ L ≤ K, ∃ π', Triv B L π' ∧ (L = K → π' = π) := fun L hL => by
    by_cases e : L = K
    exacts [⟨π, e ▸ h, fun _ => rfl⟩, (exists_triv fun g hg => h.le g (hL hg)).imp fun _ t => ⟨t, (absurd · e)⟩]
  have _ : Nonempty (ℕ → Form) := ⟨π⟩
  choose! P t e using this
  obtain rfl := e K le_rfl rfl
  exact (zeta_theta1 I.nodes I.odd I.z (I.cochains _) f c hK t).main (zeta_theta1 I.nodes I.odd I.z (I.cochains _) f.conj c hK t) mu
    (fun T hT gd d hd => I.fe W x c star K _ T h hT gd _ _ d (Triv.isMeas_trivial_rank_one I.nodes h I.z c hT) (Triv.isMeas_trivial_rank_one I.nodes h I.z c hT) hd) hS

theorem ImportsOrd1.c01 (I : ImportsOrd1 B) : KatzTypeMainConjecture B := by
  intro star E f W _ _ _ _ x x1 x2 x3 K hK mu π π1 π2 S hS ω sq hω
  have c : IsCoeff x := ⟨x1, x2, x3⟩
  have h : Triv B K π := ⟨fun g hg => (f.field g).1 (hK hg), π1, π2⟩
  refine ⟨_, I.nodes.meas h I.z c hS hω, ?_⟩
  by_cases ω1 : ω = 1
  · subst ω1
    refine (I.main f c mu h hS).trans (.of_eq (congrArg (fun ρ : MatRep _ _ _ => ρ.SelmerDeterminant _ E S) ?_))
    exact MonoidHom.ext fun g => by simp
  obtain ⟨U, hU, -, prim⟩ := exists_primitive W I.odd hK
  obtain ⟨T, k, am, -⟩ := exists_ample I.odd hK (hS.union hU.toIsPrimeSet)
  obtain ⟨k, kU⟩ := Set.union_subset_iff.1 k
  refine Chain.quadratic1 I.nodes (am.chain hS k) I.odd hK h I.z c sq hω ?_
  replace hω := hω.mono k
  obtain ⟨L, hL, e⟩ : ∃ L : LimitField p, L.toSubgroup ≤ K.toSubgroup ∧ ∀ g : K.toSubgroup, ↑g ∈ L ↔ ω g = 1 :=
    ⟨⟨ω.toMonoidHom.ker.map K.toSubgroup.subtype, K.isOpen.isOpenMap_subtype_val _ (sign_lc sq {1})⟩, Subgroup.map_subtype_le _,
      fun _ => Subgroup.mem_map_iff_mem K.toSubgroup.subtype_injective⟩
  have h2 : L.toSubgroup.relIndex K = 2 := by
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 ω1
    rw [Subgroup.relIndex, show L.toSubgroup.subgroupOf K = ω.toMonoidHom.ker from Subgroup.ext e]
    refine Subgroup.index_eq_two_iff.2 ⟨a, fun b => ?_⟩
    rcases sign_cases (sq b) with e | e <;> simp [e, (sign_cases (sq a)).resolve_left ha]
  have hT := am.level
  have hT' := hT.mono hL
  have := zpFinite hT
  have := zpFinite hT'
  obtain ⟨π', h'⟩ := exists_triv (K := L) fun g hg => h.le g (hL hg)
  have hr := isRep_universalChar W hT
  have g1 := Selmer.selIdeal_res_quadratic I.odd (.xi hK hT) hL (fun w hw g hg => (e ⟨g, hg.2⟩).2 (hω w hw _ hg.1)) hr h2
    (ω := (Units.map (algebraMap W _).toMonoidHom).comp (toW W ω)) (fun g hg => by simp [(e g).1 hg])
    fun g hg => Units.ext (by simp [(sign_cases (sq g)).resolve_left (mt (e g).2 hg)])
  rw [(selIdeal_eq (K := L) (le_trans hL hK) hT' (push W (Cl.map hL (subset_refl T))).toRingHom (local_push _) (by simp)).2,
    ← hr.span_selDet (.xi hK hT), ← (isRep_sign W sq hT hω).span_selDet (.xi hK hT), Ideal.span_singleton_mul_span_singleton] at g1
  obtain ⟨u, u4, -, hu⟩ := I.nodes.ext I.z (Triv.seq1 h hT) (Triv.seq1 h' hT') hL star
  obtain ⟨v, hv⟩ := c.root I.odd u4
  have z1 : push W (Cl.map hL (subset_refl T)) (theta B star π' x 1 T) = algebraMap W _ v * (theta B star π x 1 T * theta B star π x ω T) := c.ext fun ψ => by
    have := (hu _ _ T 1 _ (Triv.seq1 h hT) (Triv.seq1 h' hT') ψ.isFinChar.isSeqChar).2 (π2.mono fun _ a => a.rank) (h.isBC h' hL) Bool
      (fun i => cond i 1 (toPadicComplexChar ω)) h2.symm
      (by rintro (_ | _); exacts [⟨(sign_lc sq).comp fun u => algebraMap ℚ_[p] ℂ_[p] (u : ℤ_[p]), fun w hw g hg => by simp [toPadicComplexChar, hω w hw g hg]⟩, ⟨.const 1, fun _ _ _ _ => rfl⟩])
      (by rintro (_ | _) g <;> simp [toPadicComplexChar, (e (incl hL g)).1 g.2])
      (Bool.injective_iff.2 fun k => ω1 (DFunLike.ext _ _ fun g => Units.ext (PadicInt.ext (show PadicInt.Coe.ringHom (ω g).1 = 1 by simpa [toPadicComplexChar] using DFunLike.congr_fun k g))))
    rw [FiniteOrderCharacter.ev_push, map_mul, map_mul, I.nodes.ev h' I.z c hT' fun _ _ _ _ => rfl, I.nodes.ev h I.z c hT hω, I.nodes.ev h I.z c hT fun _ _ _ _ => rfl, FiniteOrderCharacter.ev_algebraMap, hv]
    have up' : ∀ g, up ψ.pull g = ψ.u (toCl _ T g) := fun _ => rfl
    have up2 : ∀ g, up (toPadicComplexChar ω) g = ofZp p (ω g) := fun _ => rfl
    have i' : ∀ g, incl hL g = Subgroup.inclusion hL g := fun _ => rfl
    simp only [Fintype.prod_bool, cond_true, cond_false, up', up2, i', mul_comm _ (ofZp p _)] at this
    simpa [up] using this
  have a := ((I.main f c (fun g hg => mu g (hL hg)) h' hT').map (push W (Cl.map hL (subset_refl T)))).trans (Fitting.associated_of_span_eq g1)
  rw [z1, associated_isUnit_mul_left_iff (v.isUnit.map _)] at a
  exact cancel_assoc ((am.chain hU kU).isPrimitive (isSys_xi W I.odd hK) prim).mem_nonZeroDivisors (((I.main f c mu h hT).symm.mul_right _).trans a)

theorem theta_xi_of_rankOneKatzMeasure (n : Nodes) (h : B.IsStd) (z : RankOneKatzMeasure B) : KatzTypeMainConjecture B :=
  ImportsOrd1.c01 ⟨B.odd, z, fun s => Zeta.hasCochains h (Typ.good_katz B s) (Typ.isStd_katz h s), n.fe B z, n⟩

theorem thetaXiComparison_and_fixedCoefficients (n : Nodes) (sp : Spec) (fx : FixedZ) (h : B.IsStd) (z : RankOneKatzMeasure B) : ThetaXiComparison B ∧ ThetaXiFixedCoefficients B :=
  ⟨sp B (theta_xi_of_rankOneKatzMeasure n h z), fx B z (theta_xi_of_rankOneKatzMeasure n h z)⟩

theorem main (n : Nodes) (sp : Spec) (fx : FixedZ) (z : ∀ {p : ℕ} [Fact p.Prime] (B : Base p), B.IsStd → RankOneKatzMeasure B) :
    Main := fun B h => thetaXiComparison_and_fixedCoefficients n sp fx h (z B h)

end ArtinAllFieldsProofs.C
