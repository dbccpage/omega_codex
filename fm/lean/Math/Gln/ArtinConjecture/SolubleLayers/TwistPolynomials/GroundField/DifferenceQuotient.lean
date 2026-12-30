import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.ReducedPolynomials
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.TwistedPoints
noncomputable section
namespace ArtinSoluble.G.Base
open R Charts TrivSqZeroExt

variable {p : ℕ} [Fact p.Prime] {D : Setting p} (C : Ctx D) {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → Place p}

theorem red_π : C.red (C.ζ - 1) = 0 := by
  refine eq_zero_of_pow_eq_zero (n := p) ?_
  rw [map_sub, sub_pow_char, ← map_pow, ← Units.val_pow_eq_pow_val, C.ζ_prim.pow_eq_one]; simp

theorem π_ne : (C.ζ : C.O) - 1 ≠ 0 := sub_ne_zero.mpr fun h => C.ζ_prim.ne_one (Fact.out : p.Prime).one_lt (Units.ext h)

theorem π_dvd (g : 𝔾 p) : (C.ζ : C.O) - 1 ∣ C.cyc g - 1 := by
  obtain ⟨i, -, e⟩ := C.ζ_prim.eq_pow_of_mem_rootsOfUnity (ξ := C.cyc g) (congrFun C.cyc_pow g)
  rw [← e]; exact sub_one_dvd_pow_sub_one _ i

abbrev Cong : Type := QuadraticAlgebra C.O 0 (C.ζ - 1)

def pairMemberHom (d : Bool) : Cong C →+* C.O :=
  .mk' ⟨⟨fun x => x.re + cond d (C.ζ - 1 : C.O) 0 * x.im, by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]⟩,
    fun x y => by cases d <;> simp <;> ring⟩ fun x y => by simp; ring
                                                           all_goals (first | (simp_all; done) | measurability | linarith | (push_cast; ring1) | (field_simp; done) | (field_simp; ring1) | (simp; ring1) | (norm_cast; done) | (congr 2; done) | (congr!; done) | (ext; rfl) | (funext; simp; done) | (dsimp only; rfl) | cat_disch | tauto | grind | aesop | with_unfolding_all rfl)

theorem memb_eq_re_add_mul_im (d x) : pairMemberHom C d x = x.re + cond d (C.ζ - 1 : C.O) 0 * x.im := rfl

def jet : Cong C →+* DualNumber C.κ :=
  .mk' ⟨⟨fun x => inl (C.red x.re) + inr (C.red x.im), by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]⟩,
    fun x y => by ext <;> simp [red_π, -map_sub]⟩ fun x y => by ext <;> simp

theorem jet_apply (x) : jet C x = inl (C.red x.re) + inr (C.red x.im) := rfl

def cy (d : Bool) : C.UnitValuedFunctions := cond d C.cyc 1

variable {C}

theorem isUnit_cong {x : Cong C} (h : C.red x.re ≠ 0) : IsUnit x := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, C.isUnit_iff]; simpa [QuadraticAlgebra.norm_def, red_π, -map_sub]

theorem isFin_cyclotomicTwist (d) : C.IsFin D.K (cy C d) := by cases d; exacts [Ctx.isFin_one le_rfl, (Ctx.cyc_spec (isFld_K D)).2.1]

theorem through_mul_cyclotomicTwist {χ v} (h : C.Through D.K χ v) (d) : C.Through D.K (χ * cy C d) v :=
  (h.mul_iff le_rfl (isFin_cyclotomicTwist d).1).mpr fun g a b => by cases d; exacts [rfl, (Ctx.cyc_spec (isFld_K D)).2.2.2.2 g b (h.line.deep.2 ⟨a, b⟩)]

theorem sub_one_dvd_coef_cyc_sub {χ} (r : C.Reg D.K χ) : (∀ d, C.Reg D.K (χ * cy C d)) ∧ ∀ e (J : Set (Place p)), J.Finite → (∀ v ∈ J, C.Through D.K χ v) →
    (C.ζ : C.O) - 1 ∣ C.coef D.K (χ * C.cyc) e J - C.coef D.K χ e J := by
  obtain ⟨tw, -, -, u, -⟩ := Ctx.cyc_spec (C := C) (isFld_K D)
  obtain ⟨a, b⟩ := r.mul tw.isChar (Ideal.span_singleton_ne_top fun h => (C.isUnit_iff _).mp h (red_π C))
    (fun g _ => Ideal.mem_span_singleton.mpr (π_dvd C g)) fun v h => .inl (u v (h <| .inl ·))
  exact ⟨by rintro (_ | _); exacts [by simpa [cy], a], fun e J h t => Ideal.mem_span_singleton.mp (b e J h fun v h => ⟨t v h, through_mul_cyclotomicTwist (t v h) true⟩)⟩

theorem exists_pair_char {S} (hS : IsLevel D.K S) : ∃ (U : OpenSubgroup (Cl D.K.toSubgroup S)) (n : _ ⧸ U.toSubgroup →* Cong C),
    (∀ d (g : D.GK), pairMemberHom C d (n (toCl _ S g)) = cy C d g) ∧ (∀ g : D.GK, eps p g = 1 → n (toCl _ S g) = 1) ∧ ∃ R, C.Small R ∧ ∀ d x, pairMemberHom C d (n x) ∈ R := by
  have := System.zpFinite hS
  obtain ⟨tw, -, -, u, he⟩ := Ctx.cyc_spec (C := C) (isFld_K D)
  obtain ⟨T, hT, l⟩ := Char.isChar_iff.mp tw.isChar
  obtain ⟨ψ, sm, hψ⟩ := l.of_unr hT hS.toIsPrimeSet fun v h => u v (h <| hS.pPlaces_subset ·)
  replace hψ : ∀ g : D.GK, ψ (toCl _ S g) = C.cyc g := fun g => cl_coe g ▸ hψ g g.2
  have : Finite ψ.range := Finite.of_injective _ (Subgroup.inclusion_injective (K := rootsOfUnity p C.O) (by
    rintro _ ⟨x, rfl⟩
    obtain ⟨g, rfl⟩ := toCl_surjective _ _ x
    rw [hψ]; exact congrFun C.cyc_pow g))
  choose a ha using (toCl_surjective D.K.toSubgroup S).forall (p := fun x => ∃ a : C.O, (ψ x : C.O) = 1 + (C.ζ - 1) * a) |>.mpr
    fun g => (π_dvd C g).imp fun a h => by rw [hψ, ← h]; ring
  have a0 : ∀ x, ψ x = 1 → (⟨1, a x⟩ : Cong C) = 1 := fun x h => QuadraticAlgebra.ext rfl (show a x = 0 by simpa [h, π_ne] using ha x)
  let n : Cl D.K.toSubgroup S →* Cong C := ⟨⟨fun x => ⟨1, a x⟩, a0 1 ψ.map_one⟩, fun x y => QuadraticAlgebra.ext (by simp) (mul_left_cancel₀ (π_ne C) (by
    have := ha (x * y)
    rw [map_mul, Units.val_mul, ha, ha] at this
    simp only [QuadraticAlgebra.im_mul]; linear_combination -this))⟩
  have hn : ∀ d x, pairMemberHom C d (n x) = cond d (ψ x : C.O) 1 := by rintro (_ | _) x <;> simp [memb_eq_re_add_mul_im, n, ha]
  refine ⟨⟨ψ.ker, ψ.ker.isOpen_of_isClosed_of_finiteIndex sm.isClosed_ker⟩, QuotientGroup.lift ψ.ker n a0,
    fun d g => (hn _ _).trans (by cases d <;> simp [cy, hψ]), fun g h => a0 _ ((hψ g).trans (he g g.2 h)), ?_⟩
  obtain ⟨R, s, m⟩ := sm
  refine ⟨R, s, ?_⟩
  rintro d ⟨x⟩
  obtain ⟨y, -, e⟩ := m x
  change pairMemberHom C d (n x) ∈ R
  rw [hn, e]
  cases d; exacts [R.one_mem, R.add_mem R.one_mem y.2]

variable {P : Pt C} {ν : D.GK →* (DualNumber C.κ)ˣ} {ρ : MatRep D.GK (ZMod p) (DualNumber C.κ)}

theorem Pt.IsCyclotomicTwist.fst_apply (h : P.IsCyclotomicTwist false ν ρ) (h1 : ∀ g, (ν g).1.fst = 1) (g i j) : (ρ g i j).fst = P.U false g i j := by
  simp [h.eq, h1, algebraMap_eq_inl]

theorem Pt.IsCyclotomicTwist.isUnit_selmerDet_of_twist (h : P.IsCyclotomicTwist false ν ρ) (h1 : ∀ g, (ν g).1.fst = 1) (r : P.Regular) (e) : IsUnit (ρ.selmerDetGenerator P.A P.S (P.Z e)) := by
  have := h.rep.selmerDetGenerator_map (P.bal e) (.id P.A) (fstHom C.κ C.κ C.κ).toRingHom fun _ => rfl
  rw [show ρ.map (fstHom C.κ C.κ C.κ).toRingHom = P.U false from MonoidHom.ext fun g => Matrix.ext (h.fst_apply h1 g)] at this
  exact isUnit_iff_isUnit_fst.mpr (this.isUnit (r.isUnit_selmerDet_of_regular false e))

set_option maxHeartbeats 800000 in
theorem Pt.Regular.exists_cyc (r : P.Regular) : ∃ (ν : D.GK →* (DualNumber C.κ)ˣ) (ρ : _), P.IsCyclotomicTwist false ν ρ ∧ (∀ g, (ν g).1.fst = 1) ∧ (∃ g, (ν g).1.snd = 1) ∧
    ∀ {χ'}, P.Adj χ' → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → Place p}, Distinct D.K w → (∀ i, P.PassesThroughLine false (w i)) → (∀ i, C.Through D.K χ' (w i)) →
      ∀ e, ∃ x : Finset ι → Cong C, (∀ d J, pairMemberHom C d (x J) = C.A D.K (χ' * cy C d) w e J) ∧ ∀ J, jet C (x J) = pminor (P.green ρ w e) J := by
  obtain ⟨U, n, hn, n1, R₁, s₁, m₁⟩ := exists_pair_char (C := C) P.level
  let m := (jet C).toMonoidHom.comp n
  let μ := (m.comp (QuotientGroup.mk' _)).toHomUnits
  obtain ⟨ρ, tw⟩ : ∃ ρ, P.IsCyclotomicTwist false (μ.comp (toCl _ P.S).toMonoidHom) ρ :=
    have := QuotientGroup.discreteTopology (N := U.toSubgroup) U.isOpen
    ⟨((P.U false).base (DualNumber C.κ)).twist (μ.comp (toCl _ P.S).toMonoidHom), fun _ => rfl, fun g h => Units.ext ((congrArg (jet C) (n1 g h)).trans (map_one _)),
      ((P.isRep false).base (DualNumber C.κ)).twist_cl (.of_isLocallyConstant ((IsLocallyConstant.of_discrete m).comp_continuous QuotientGroup.continuous_mk))⟩
  have hμ : ∀ g, (μ.comp (toCl _ P.S).toMonoidHom g).1 = jet C (n (toCl _ P.S g)) := fun _ => rfl
  have re : ∀ g : D.GK, (n (toCl D.K.toSubgroup P.S g)).re = 1 := fun g => by simpa [memb_eq_re_add_mul_im, cy] using hn false g
  have h1 : ∀ g, (μ.comp (toCl _ P.S).toMonoidHom g).1.fst = 1 := fun g => by rw [hμ]; simp [jet_apply, re]
  refine ⟨_, ρ, tw, h1, ?_, fun {χ'} a ι _ _ w d t t' e => ?_⟩
  · obtain ⟨g, hg, e⟩ := C.cyc_surj
    have h := hn true ⟨g, D.K1_le_K hg⟩
    simp only [memb_eq_re_add_mul_im, re, cy, cond_true, e] at h
    refine ⟨⟨g, D.K1_le_K hg⟩, ?_⟩
    rw [hμ]; simp [jet_apply, (mul_eq_left₀ (π_ne C)).mp (eq_sub_of_add_eq' h)]
  have := System.zpFinite a.level
  obtain ⟨f, hf⟩ := exists_point a.twist.isChar a.level Set.subset_union_right
  have k : P.S ⊆ P.S ∪ cond' C χ' := Set.subset_union_left
  have out : ∀ i, w i ∉ P.S ∪ cond' C χ' := fun i h => h.elim (t i).notMem (notMem_cond (t' i))
  have r0 : C.Reg D.K χ' := by simpa [ob] using a.reg false
  have ln := fun i => hf.line .K (out i) (t' i) e
  simp only [sys_K, mark_K] at ln
  obtain ⟨F, hF⟩ : ∃ F, F = twPt p (Cl.map le_rfl k) ((algebraMap C.O (Cong C)).comp f.toRingHom) n := ⟨_, rfl⟩
  have FG : ∀ g, F (Iwasawa.of _ (toCl _ _ g)) = algebraMap C.O _ (f (Iwasawa.of _ (toCl _ _ g))) * n (toCl _ P.S g) := fun g => by rw [hF, twPt_of, ← cl_coe, ← cl_coe, Cl.map_cl]; exacts [rfl, g.2]
  have tF : (C.X.sys e false).Through _ (marks C w) F := through_of_agree (.map ⟨kuriharaRichHypotheses_of_isPoint hf r0.nondeg e, fun i => C.isDeep (t i).line, out,
    (Pt.through_sys d t e).inj, fun i => (ln i).1, fun i => (ln i).2⟩ (algebraMap C.O _)) (fun l => by rw [hF, twPt_alg]) fun g h => by rw [FG, n1 g h, mul_one]; rfl
  have ma : ∀ d x, pairMemberHom C d (algebraMap C.O _ x) = x := by simp [memb_eq_re_add_mul_im]
  have mem : ∀ b, ∃ u, IsUnit u ∧ ∀ J, pairMemberHom C b ((C.X.sys e false).kurihara _ (marks C w) F J) = u * C.A D.K (χ' * cy C b) w e J := fun b => by
    obtain ⟨R₂, s₂, m₂⟩ := hf.small
    obtain ⟨R, s, l₁, l₂⟩ := C.directed s₁ s₂
    obtain ⟨u, hu, h⟩ := a.kurihara (b := false) (isFin_cyclotomicTwist b) ((sub_one_dvd_coef_cyc_sub r0).1 b) (f := ⟨(pairMemberHom C b).comp F, fun l => by
        change pairMemberHom C b (F _) = _
        rw [hF, twPt_alg]; exact (ma _ _).trans (f.commutes l)⟩)
      ⟨hf.level, hf.R_subset, nofun, ⟨R, s, fun x => by
        change (pairMemberHom C b).comp F x ∈ R
        rw [hF, comp_twPt]
        exact evalAt_mem _ _ R.toSubring (fun x => by simp only [RingHom.comp_apply, ma]; exact l₂ (m₂ x)) (fun x => l₁ (m₁ b x)) _⟩, fun g hg => by
        change pairMemberHom C b (F _) = _
        rw [cl_coe ⟨g, hg⟩, FG, map_mul, ma, hn, ← cl_coe, hf.eq g hg]; rfl⟩ d (fun i => through_mul_cyclotomicTwist (t' i) b) out e
    exact ⟨u, hu, (h _).mp (tF.isKurihara.map (pairMemberHom C b))⟩
  obtain ⟨v, hv⟩ : ∃ v, ∀ J, jet C ((C.X.sys e false).kurihara _ (marks C w) F J) = v * pminor (P.green ρ w e) J := by
    obtain ⟨F₀, h₀⟩ : ∃ F₀, F₀ = twPt p (.id _) ((algebraMap C.κ (DualNumber C.κ)).comp (C.red.comp P.f.toRingHom)) m := ⟨_, rfl⟩
    have t₀ : (C.X.sys e false).Through P.S (marks C w) F₀ := through_of_agree ((Pt.through_sys d t e).map (algebraMap C.κ _))
      (fun l => by rw [h₀, twPt_alg]) fun g h => by simp [h₀, m, n1 g h]
    have e₀ : (jet C).comp F = F₀.comp (System.lower D.K.toSubgroup C.X.Λ k).toRingHom := by
      rw [hF, h₀, comp_twPt, ← twPt_push, RingHom.comp_assoc, ← red_point P.point hf k a.red]
      exact congrArg (twPt p _ · m) (RingHom.ext fun x => by simp [jet_apply, algebraMap_eq_inl])
    let A' := Iwasawa P.A (Cl D.K.toSubgroup P.S)
    let _ : Algebra A' (DualNumber C.κ) := (evalAt (algebraMap P.A (DualNumber C.κ)) m).toAlgebra
    have tower : ∀ x, RingHom.id _ (algebraMap P.A (DualNumber C.κ) x) = algebraMap A' _ (algebraMap P.A A' x) := fun x => (evalAt_alg (algebraMap P.A (DualNumber C.κ)) m x).symm
    have L := tw.lined d t e
    have L' : ρ.Lined A' (D.side e) P.S (P.Z e) (marks C w) (rows C _ w) := L.map (.id _) (algebraMap P.A A') tower
    have hG : ρ.green A' P.S (P.Z e) (marks C w) (rows C _ w) = P.green ρ w e := L.green_map (tw.isUnit_selmerDet_of_twist h1 r e) (.id _) (algebraMap P.A A') tower
    obtain ⟨u, hu⟩ := C.I.laws.kurihara_truth (A := A') (f := F₀) (W := ρ) (b := false) P.modulus (.id _) (comul p C.X.Λbar (.id _))
      (fun x => by
        refine .trans ?_ (twPt_mapCoeff p (.id _) (algebraMap P.A (DualNumber C.κ)) m _ x)
        rw [h₀]
        exact congrArg (twPt p _ · m x) (RingHom.ext fun x => congrArg (algebraMap C.κ _) (P.alg_mapCoeff x).symm))
      (MonoidHom.ext fun g => Matrix.ext fun i j => by
        rw [tw.eq]
        change twPt p (.id _) (algebraMap P.A (DualNumber C.κ)) m ((C.X.V.twist (D.branch _ false)).twistBy (toCl _ P.S) g i j) =
          m (toCl _ P.S g) * algebraMap P.A _ ((C.X.V.twist (D.branch _ false)).twistBy (toCl _ P.S) g i j)
        rw [MatRep.twistBy_apply, map_mul, map_mul, twPt_of, twPt_alg, mul_left_comm, mul_assoc]; rfl) t₀ L'
    simp only [RingHom.id_apply] at hu
    simp only [← tF.kurihara_map, e₀, t₀.kurihara_level a.level k out, hu, hG, ← mul_assoc,
      L'.galVec_eq_mul_principalMinor ((tw.rep.selmerDetGenerator_map (P.bal e) (algebraMap P.A A') (.id _) tower).symm.isUnit (tw.isUnit_selmerDet_of_twist h1 r e))]
    exact ⟨_, fun _ => rfl⟩
  generalize (C.X.sys e false).kurihara _ (marks C w) F = Dn at mem hv
  choose u hu mem using mem
  have u0 : ∀ b, pairMemberHom C b (Dn ∅) = u b := fun b => by rw [mem, ((sub_one_dvd_coef_cyc_sub r0).1 b).A_empty, mul_one]
  have v0 : jet C (Dn ∅) = v := by rw [hv, pminor, Matrix.det_isEmpty, mul_one]
  obtain ⟨y, hy⟩ := (isUnit_cong (x := Dn ∅) (by simpa [← u0, memb_eq_re_add_mul_im, C.isUnit_iff] using hu false)).exists_left_inv
  exact ⟨fun J => y * Dn J, fun b J => by rw [map_mul, mem, ← u0, ← mul_assoc, ← map_mul, hy, map_one, one_mul],
    fun J => by rw [map_mul, hv, ← v0, ← mul_assoc, ← map_mul, hy, map_one, one_mul]⟩

end ArtinSoluble.G.Base
