import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.CentreLocalConditions
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Diagonal
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Forms
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation.PowerSeriesValues
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.Companions₂.CentreLocalConditions
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC Iwasawa
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open scoped An
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u v : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {R R' ν k A A' A'' Γ σ : Type} [CommRing R] [IsCNL R] [PComplete p R] [CommRing R'] [IsCNL R'] [PComplete p R'] [Fintype ν] [DecidableEq ν]
  [Field k] [CommRing A] [CommRing A'] [CommRing A''] {Y T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R} {x : MatRep F.G ν R} (r : Retr 𝒯 Y T)

theorem odd : p ≠ 2 := by have : 7 ≤ p := Fact.out; omega
theorem form_map (a : A →+* A') (b : A' →+* A'') (c : Form Γ σ A) : (c.map a).map b = c.map (b.comp a) := Finsupp.ext fun _ => rfl
theorem form_id (c : Form Γ σ A) : c.map (.id _) = c := Finsupp.ext fun _ => rfl
scoped instance local_C : IsLocalHom (PowerSeries.C (R := A)) := ⟨fun _ h => by simpa using h.map PowerSeries.constantCoeff⟩
local instance isCNL_powerSeries : IsCNL R⟦X⟧ := by first | exact {} | (open scoped MC.Annihilation in infer_instance)
local instance isCNL_iwasawaAlgebra : IsCNL (Iwasawa R 𝒯.G) := {}

theorem rep_apply (g i l) : r.rep x g i l = of _ (r.φ (T.toCl g)) *
    algebraMap R⟦X⟧ _ (onePow R (unitLog₂ (F.ε g) / 𝒯.d (r.φ (T.toCl g))) * .C (x g i l)) := rfl

theorem loc_apply (g i l) : locTw 𝒯.π (cpt x u) g i l = of R (𝒯.π g) * algebraMap R _ (cpt x u g i l) := rfl

section
variable (φ : R →+* R') [IsLocalHom φ]
theorem rep_map : (r.rep x).map (Det.imap _ φ) = r.rep (x.map φ) := DFunLike.ext _ _ fun g => Matrix.ext fun i l => by
  change Det.imap _ φ (r.rep x g i l) = _
  simp only [rep_apply, map_mul, mapCoeff_of, mapCoeff_algebraMap, Det.map_onePow, PowerSeries.map_C]; rfl

theorem loc_map : locTw 𝒯.π (cpt (x.map φ) u) = (locTw 𝒯.π (cpt x u)).map (mapCoeff _ φ) := DFunLike.ext _ _ fun g => Matrix.ext fun i l => by
  change _ = mapCoeff _ φ (locTw 𝒯.π (cpt x u) g i l)
  simp only [loc_apply, map_mul, mapCoeff_of, mapCoeff_algebraMap]; rfl

theorem atU_comp_mapCoeff (f : 𝔸 R' 𝒯.G →+* A) : (atU f).comp (mapCoeff _ φ) = atU (f.comp (measureRingMap φ)) := RingHom.ext fun a => by
  simp only [RingHom.comp_apply, measureRingMap, mapCoeff_mapCoeff]
  exact congrArg (fun φ => f (mapCoeff _ φ a)) (RingHom.ext fun a => (BoundaryRing₂.mapAlg φ a).symm)

theorem measureMap_algebraMap (a) : measureRingMap φ (algebraMap R (𝔸 R 𝒯.G) a) = algebraMap R' _ (φ a) := by
  rw [IsScalarTower.algebraMap_apply R (𝕆 R), measureRingMap, mapCoeff_algebraMap, BoundaryRing₂.mapAlg, ← IsScalarTower.algebraMap_apply]
end

theorem loc_cont (h : Small T x) : (locTw 𝒯.π (cpt x u)).Cont (Iwasawa R 𝒯.G) := fun i l => by
  have a := (Det.isCont_char (p := p) (univChar R 𝒯.G) (Det.of_sub (p := p))).comp 𝒯.π.continuous
  have b := ((h.isRep.cont i l).localHom (algebraMap R (Iwasawa R 𝒯.G))).comp (B.loc F.K u.emb).continuous
  exact (a.mul b).congr fun g => (loc_apply g i l).symm

theorem cpt_aux [Algebra A A'] (y : MatRep F.G ν A) (χ : F.G →* Aˣ) (χ' : v.K.fixingSubgroup →* Aˣ) (ψ : F.G →* A'ˣ) (a : ∀ g, χ (B.loc F.K v.emb g) = χ' g)
    (b : ∀ g, ψ g = 1) : cpt (((y.twist χ).base A').twist ψ) v = ((cpt y v).twist χ').base A' := DFunLike.ext _ _ fun g => Matrix.ext fun i l => by
  change (ψ (B.loc F.K v.emb g)).1 * algebraMap A A' (χ (B.loc F.K v.emb g) * cpt y v g i l) = algebraMap A A' (χ' g * cpt y v g i l)
  rw [a, b, Units.val_one, one_mul]

local instance isLocalHom_amap (φ : R →+* R') [IsLocalHom φ] : IsLocalHom (measureRingMap (G := 𝒯.G) φ) := inferInstanceAs (IsLocalHom (mapCoeff 𝒯.G (𝕆.map φ)))

theorem edge (h : Small T x) (n : v ≠ u) : AtEdge (inc R 𝒯.G) (cpt (r.rep x) v) := by
  have := Det.edge h (1 : F.G →ₜ* 𝒯.G) v
  rw [universalTwist, cpt_aux _ _ ((onePow R).comp (unitLog₂.comp fixingCyclotomicCharacter))] at this
  · rwa [r.cpt_away n, atInf]
  · intro g; simp only [MonoidHom.comp_apply, Det.ε_loc]
  · exact fun _ => (univChar R⟦X⟧ 𝒯.G).map_one

variable (t j x) in
def IsAway (d : Conds B F ν (𝔸 R 𝒯.G)) : Prop :=
  ∀ v ≠ u, IsPos t ((algebraMap R⟦X⟧ (𝕀 R 𝒯.G)).comp (PowerSeries.C.comp (j.comp (CharacterCase.CharacterBoundary.unr u.K)))) (inc R 𝒯.G) (cpt (r.rep x) v) (d v)

variable (t j) in
theorem isAway (h : Small T x) : IsAway t j x r ((away t j x).map (algebraMap _ _)) := fun v n => by
  have e := edge r h n
  obtain ⟨a, b⟩ := isPos_away (t := t) (j := j) h v
  rw [r.cpt_away n] at e ⊢
  exact b.map odd a (algebraMap R⟦X⟧ (𝕀 R 𝒯.G)) (algebraMap (𝕆 R) (𝔸 R 𝒯.G)) (RingHom.ext fun _ => (mapCoeff_algebraMap ..).symm) e

variable {f : 𝔸 R 𝒯.G →+* k} {c : Half u × ν → Form u.K.fixingSubgroup ν k} {d d' : Conds B F ν (𝔸 R 𝒯.G)} {g : u.K.fixingSubgroup}

theorem comp_here (f : 𝔸 R 𝒯.G →+* A) : atU f = (f.comp (inc R _)).comp (mapCoeff _ PowerSeries.C) := by rw [RingHom.comp_assoc, An.Two.Aux.inc_comp]

theorem map_here (f : 𝔸 R 𝒯.G →+* A) : (cpt (r.rep x) u).map (f.comp (inc R _)) = (locTw 𝒯.π (cpt x u)).map (atU f) := by rw [comp_here, r.cpt_here]; rfl

theorem isReg (h : Small T x) (o : Off (atU f) (locTw 𝒯.π (cpt x u)) g) : IsReg B (f.comp (inc R _)) (r.rep x) := fun v => by
  obtain rfl | n := eq_or_ne v u
  · exact Off.regular ⟨o.eps, by rw [map_here]; exact o.det⟩
  obtain ⟨g, e⟩ := CohomologyPosition.CocycleGenerators.exists_det (edge r h n)
  have := e (padicIntHom p _) 1
  rw [map_one, one_smul] at this
  exact regular_of (g := g) (this.map f).ne_zero ((e _ _).map f).ne_zero

variable {r} in
theorem IsAway.cond (a : IsAway t j x r d) (H : IsCond (atU f) (locTw 𝒯.π (cpt x u)) c) (v) :
    IsCond (f.comp (inc R _)) (cpt (r.rep x) v) (Function.update (d.map f) u c v) := by
  obtain rfl | n := eq_or_ne v u
  · rw [Function.update_self, r.cpt_here]
    have : IsCNL k := {}
    simpa only [form_id] using CohomologyPosition.Fn.cond_map (k := H) (mapCoeff 𝒯.G PowerSeries.C) (.id _) (comp_here f)
  rw [Function.update_of_ne n]
  exact Det.cond_map (a v n).toIsCond f

variable {r} in
theorem IsAway.dvd (a : IsAway t j x r d) (b : IsAway t j x r d') (h : Small T x) (o : Off (atU f) (locTw 𝒯.π (cpt x u)) g) :
    xi (f.comp (inc R _)) (r.rep x) T (Function.update (d.map f) u c) ∣ xi (f.comp (inc R _)) (r.rep x) T (Function.update (d'.map f) u c) := by
  have (v : B.PrimesAboveP F.K) (i) : Spanned (f.comp (inc R _)) (cpt (r.rep x) v) (Function.update (d.map f) u c v) (Function.update (d'.map f) u c v i) := by
    obtain rfl | n := eq_or_ne v u
    · exact ⟨Pi.single i 1, by rw [Function.update_self, Function.update_self, Fintype.sum_single_smul, one_smul]⟩
    obtain ⟨w, e⟩ := ((a v n).isForm_iff odd (edge r h n)).1 ((b v n).form i)
    refine ⟨f ∘ w, funext fun z => ?_⟩
    have := congrArg f (congrFun e z)
    simp only [Function.update_of_ne n, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Form.on, Det.map_val] at this ⊢
    exact this
  choose M e using this
  exact Dvd.intro_left _ (xi_change (r.isRep h) h.tame (isReg r h o) M e).symm

theorem xi_iff {y : MatRep F.G ν R'} (h : Small T y) (φ : R' →+* R) [IsLocalHom φ] (e : y.map φ = x) {j' : CompletedUnramifiedIntegers p u.K →+* R'}
    (ej : ∀ a, φ (j' (CharacterCase.CharacterBoundary.unr u.K a)) = j (CharacterCase.CharacterBoundary.unr u.K a)) (o : Off (atU f) (locTw 𝒯.π (cpt x u)) g) (H : IsCond (atU f) (locTw 𝒯.π (cpt x u)) c) :
    r.xi t j x f c = 0 ↔ r.xi t j' y (f.comp (measureRingMap φ)) c = 0 := by
  have s : Small T x := e ▸ Det.small_map φ h
  have er : (r.rep y).map (Det.imap _ φ) = r.rep x := e ▸ rep_map r φ
  have a : IsAway t j x r (((away t j' y).map (algebraMap _ _)).map (measureRingMap φ)) := fun v n => by
    have er : (cpt (r.rep y) v).map (Det.imap _ φ) = cpt (r.rep x) v := by rw [← er]; rfl
    have := (isAway t j' r h v n).map odd (edge r h n) (Det.imap _ φ) (measureRingMap φ) (Det.measureRingMap_comp_inc φ) (er ▸ edge r s n)
    rw [er] at this
    refine (congrArg (IsPos t · _ _ _) (RingHom.ext fun a => ?_)).mp this
    simp only [RingHom.comp_apply, mapCoeff_algebraMap, PowerSeries.map_C, ej]
  have b := isAway t j r s
  obtain ⟨w, eq⟩ := xi_map (B := B) (r.isRep h) h.tame (Det.imap _ φ)
  rw [Retr.xi, ← Det.conds_map, (associated_of_dvd_dvd (b.dvd a s o) (a.dvd b s o)).eq_zero_iff, ← er,
    eq _ _ _ fun v => by have := (a.cond H v).cycle; rwa [← er] at this, (w.isUnit.map _).mul_right_eq_zero, Det.conds_map, Det.conds_map,
    RingHom.comp_assoc (Det.imap _ φ), ← Det.measureRingMap_comp_inc, ← RingHom.comp_assoc, Retr.xi]

theorem exists_eval (ψ : Multiplicative ℤ_[p] →* Rˣ) (h : ∀ a, (ψ a).1 - 1 ∈ maximalIdeal R) :
    ∃ φ : R⟦X⟧ →+* R, IsLocalHom φ ∧ (∀ a, φ (.C a) = a) ∧ φ .X = ψ (.ofAdd 1) - 1 ∧ ∀ a, φ (onePow R a) = ψ a := by
  obtain ⟨φ, c, x⟩ : ∃ φ : R⟦X⟧ →+* R, (∀ a, φ (.C a) = a) ∧ φ .X = ψ (.ofAdd 1) - 1 := by
    let _ : WithIdeal R := ⟨maximalIdeal R⟩
    obtain ⟨_, _⟩ := (IsAdic.isAdicComplete_iff (I := maximalIdeal R) rfl).1 inferInstance
    exact ⟨PowerSeries.eval₂Hom (φ := .id R) continuous_id (WithIdeal.isTopologicallyNilpotent_of_mem (h (.ofAdd 1))), by simp [PowerSeries.coe_eval₂Hom]⟩
  have l := IsLocalHom.of_surjective φ fun a => ⟨_, c a⟩
  refine ⟨φ, l, c, x, fun a => (IsHausdorff.eq_iff_smodEq (I := maximalIdeal R)).2 fun n => ?_⟩
  obtain ⟨m, b, rfl⟩ : ∃ (m : ℕ) (b : Multiplicative ℤ_[p]), a = .ofAdd ((1 : ℕ) : ℤ_[p]) ^ m * b ^ p ^ n := by
    obtain ⟨b, e⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n a.toAdd)
    exact ⟨a.toAdd.appr n, .ofAdd b, Multiplicative.toAdd.injective (by simp [← e])⟩
  simp only [map_pow, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, smul_eq_mul, Ideal.mul_top]
  refine .mul (by rw [Annihilation.onePow_nat]; simp [x]) (.mono (Ideal.pow_le_pow_right n.le_succ) (.pow_pow_add_one (PComplete.mem_maximalIdeal p R) ?_ n))
  simpa only [SModEq.sub_mem, map_sub, map_one, sub_sub_sub_cancel_right] using sub_mem (map_nonunit φ _ (An.Two.Aux.onePow_mem R b)) (h b)

theorem amap_amap_C (φ : R⟦X⟧ →+* R) [IsLocalHom φ] (e : ∀ a, φ (.C a) = a) (a : 𝔸 R 𝒯.G) : measureRingMap φ (measureRingMap PowerSeries.C a) = a := by
  have : (𝕆.map φ).comp (𝕆.map PowerSeries.C) = .id _ := RingHom.ext fun a => sub_eq_zero.1 <| by
    rw [← Ideal.mem_bot, ← Ideal.map_bot (f := algebraMap R _), 𝕆.mem_map_iff]; simp [(𝕆.isLinear_coeff (R := R) _).map_sub, e]
  rw [measureRingMap, measureRingMap, mapCoeff_mapCoeff, this]; simp

theorem exists_div (a : 𝔸 R⟦X⟧ 𝒯.G) : ∃ a₀ b, ∀ (φ : R⟦X⟧ →+* R) [IsLocalHom φ], (∀ a, φ (.C a) = a) → measureRingMap φ a = algebraMap R _ (φ .X) * measureRingMap φ b + a₀ := by
  have : IsLocalHom (PowerSeries.constantCoeff (R := R)) := ⟨fun _ => PowerSeries.isUnit_iff_constantCoeff.2⟩
  obtain ⟨a₀, m⟩ : ∃ a₀ : 𝔸 R 𝒯.G, a - measureRingMap (PowerSeries.C (R := R)) a₀ ∈ RingHom.ker (measureRingMap (G := 𝒯.G) (PowerSeries.constantCoeff (R := R))) :=
    ⟨measureRingMap PowerSeries.constantCoeff a, by rw [RingHom.mem_ker, map_sub, amap_amap_C _ PowerSeries.constantCoeff_C, sub_self]⟩
  have le : RingHom.ker (𝕆.map (PowerSeries.constantCoeff (R := R))) ≤ (Ideal.span {.X}).map (algebraMap R⟦X⟧ _) := fun a e => 𝕆.mem_map_iff.2 fun k => by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, ← 𝕆.coeff_map, RingHom.mem_ker.1 e, (𝕆.isLinear_coeff (R := R) _).map_zero]
  replace m := Ideal.map_mono le ((ker_mapCoeff (p := p) _ (Ideal.fg_of_isNoetherianRing _)).le m)
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at m
  exact ⟨a₀, m.imp fun b e φ _ c => by rw [eq_add_of_sub_eq e, map_add, map_mul, amap_amap_C φ c, measureMap_algebraMap]⟩

theorem xi_near {C : Type} [NormedField C] {f : 𝔸 R 𝒯.G →+* C} (bd : ∃ M, ∀ a, ‖f a‖ ≤ M) (h : Small T x) (lam : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p])
    (c : Half u × ν → Form u.K.fixingSubgroup ν (𝔸 R 𝒯.G)) {c'} (ec : ∀ i, (c i).map f = c' i) (o : Off (atU f) (locTw 𝒯.π (cpt x u)) g)
    (H : IsCond (atU f) (locTw 𝒯.π (cpt x u)) c') (ne : r.xi t j x f c' ≠ 0) :
    ∀ᶠ z in 𝓝 1, ∀ α, f (algebraMap R _ α) = z → ∀ ψ : _ →* Rˣ, (∀ a, (ψ a).1 - 1 ∈ maximalIdeal R) → α - 1 ∣ ψ (.ofAdd 1) - 1 →
      ∀ y : MatRep F.G ν R, (∀ g, y g = (ψ (lam (T.toCl g))).1 • x g) → cpt y u = cpt x u → r.xi t j y f c' ≠ 0 := by
  obtain ⟨x', s, e⟩ : ∃ x' : MatRep F.G ν R⟦X⟧, Small T x' ∧ ∀ g i l, x' g i l = onePow R (lam (T.toCl g)) * .C (x g i l) := by
    have s := Det.small_map PowerSeries.C h
    refine ⟨(x.map PowerSeries.C).twist ((onePow R).comp (lam.comp T.toCl).toMonoidHom), ⟨?_, fun g i l => ?_, h.tame⟩, fun _ _ _ => rfl⟩
    · refine ⟨PComplete.mem_maximalIdeal p R⟦X⟧, fun i l => ((Annihilation.isCont_onePow (R := R)).comp (continuous_toAdd.comp (lam.comp T.toCl).continuous)).mul
        (s.isRep.cont i l), fun g m => ?_⟩
      have o : T.toCl g = 1 := let ⟨_, hw, hg⟩ := m; (cl_coe g).symm.trans (cl_eq_one_of_mem_I hw hg)
      simp [h.isRep.unr g m, o]
    refine (congrArg (· ∈ _) ?_).mp (add_mem (Ideal.mul_mem_right (x.map PowerSeries.C g i l) _ (An.Two.Aux.onePow_mem R (lam (T.toCl g)))) (s.one g i l))
    rw [sub_one_mul]; exact sub_add_sub_cancel ..
  obtain ⟨a, b, div⟩ := exists_div (r.xi t (PowerSeries.C.comp j) x' (.id _) fun i => (c i).map (measureRingMap PowerSeries.C))
  have key (ψ : _ →* Rˣ) (m : ∀ a, (ψ a).1 - 1 ∈ maximalIdeal R) (y : MatRep F.G ν R) (ey : ∀ g, y g = (ψ (lam (T.toCl g))).1 • x g) (eu : cpt y u = cpt x u) :
      ∃ b, r.xi t j y f c' = 0 ↔ f (algebraMap R _ (ψ (.ofAdd 1) - 1) * b + a) = 0 := by
    obtain ⟨φ, _, hC, hX, hP⟩ := exists_eval ψ m
    use measureRingMap φ b
    have : x'.map φ = y := DFunLike.ext _ _ fun g => Matrix.ext fun i l => show φ (x' g i l) = _ by rw [e, ey, map_mul, hC, hP]; rfl
    rw [← eu] at o H
    rw [xi_iff (j' := PowerSeries.C.comp j) r s φ this (fun _ => hC _) o H, ← hX, ← div φ hC, ← f.comp_apply, r.map_xi]
    simp only [form_map, show (f.comp (measureRingMap φ)).comp (measureRingMap PowerSeries.C) = f from RingHom.ext fun a => congrArg f (amap_amap_C φ hC a), ec, RingHom.comp_id]
  replace ne : f a ≠ 0 := by simpa [ne] using key 1 (by simp) x (by simp) rfl
  obtain ⟨M, le⟩ := bd
  filter_upwards [((tendsto_norm_sub_self (1 : C)).mul_const M).eventually_lt_const (u := ‖f a‖) (by simpa)]
  rintro _ lt α rfl ψ m ⟨q, e⟩ y ey eu z
  obtain ⟨b, k⟩ := key ψ m y ey eu
  rw [k, map_add, add_eq_zero_iff_neg_eq, e, map_mul (algebraMap _ _), mul_assoc, map_mul, map_sub, map_sub, map_one, map_one] at z
  rw [← z, norm_neg, norm_mul] at lt
  exact lt.not_ge (by gcongr; exact le _)

theorem rep_scalar (f : 𝔸 R 𝒯.G →+* k) (g) : ∃ a ≠ (0 : k), (r.rep x g).map (f.comp (inc R _)) = a • (x g).map (f.comp (algebraMap R _)) ∧
    (unitLog₂ (F.ε g) ≠ 𝒯.d (r.φ (T.toCl g)) → ∀ b, b - 1 ∈ maximalIdeal R → (a * f (algebraMap R _ b)) ^ 2 ≠ 1) := by
  refine ⟨f (of _ (r.φ (T.toCl g)) * algebraMap _ _ (𝕆.of R (onePow R (unitLog₂ (F.ε g) / 𝒯.d (r.φ (T.toCl g)))))),
    (((univChar (𝕆 R) 𝒯.G _).isUnit.mul (((Units.isUnit _).map _).map _)).map f).ne_zero, Matrix.ext fun i l => ?_, fun n b m => ?_⟩
  · simp only [Matrix.map_apply, Matrix.smul_apply, RingHom.comp_apply, rep_apply, inc, map_mul, mapCoeff_of, mapCoeff_algebraMap, smul_eq_mul, mul_assoc,
      IsScalarTower.algebraMap_apply R (𝕆 R) (𝔸 R 𝒯.G)]
    rfl
  rw [← div_ne_one] at n
  generalize unitLog₂ (F.ε g) / _ = d at n ⊢
  have un := (An.Two.Aux.onePow_ne R (a := d ^ 2) fun e => n (by simpa using congrArg Multiplicative.toAdd e)).map (algebraMap _ (𝔸 R 𝒯.G))
  have a := (residue_eq_zero_iff _).2 (Det.of_sub (p := p) (R := 𝕆 R) (r.φ (T.toCl g)))
  have b := (residue_eq_zero_iff _).2 (map_nonunit (algebraMap _ (𝔸 R 𝒯.G)) _ (map_nonunit (algebraMap R (𝕆 R)) _ m))
  rw [← map_mul, ← map_pow, ← sub_ne_zero, ← f.map_one, ← map_sub, IsScalarTower.algebraMap_apply R (𝕆 R)]
  refine (IsUnit.map f ?_).ne_zero
  simp only [map_sub, map_one, sub_eq_zero] at a b
  rw [← residue_ne_zero_iff_isUnit] at un ⊢
  simpa only [map_sub, map_pow, map_mul, a, b, map_one, one_mul, mul_one, Units.val_pow_eq_pow_val] using un

theorem inc_const : (inc R 𝒯.G).comp (algebraMap R _) = algebraMap R _ := RingHom.ext fun a => by
  rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R R⟦X⟧ (𝕀 R 𝒯.G), IsScalarTower.algebraMap_apply R (𝕆 R) (𝔸 R 𝒯.G), inc, mapCoeff_algebraMap]; rfl

theorem map_map [Group Γ] (y : MatRep Γ ν A) (a : A →+* A') (b : A' →+* A'') : (y.map a).map b = y.map (b.comp a) := rfl
theorem nf_map₂ [Group Γ] (y : MatRep Γ ν A) (a : A →+* A') (b : A' →+* A'') (g s) : (nf (y.map a) g s).map b = nf (y.map (b.comp a)) g s := nf_map ..
theorem Off.comp {y : MatRep _ ν A} {a : A →+* A'} {f : A' →+* k} (o : Off f (y.map a) g) : Off (f.comp a) y g := ⟨o.1, o.2⟩

theorem exists_conds {y : MatRep F.G ν R'} (h : Small T y) (φ : R' →+* R) [IsLocalHom φ] {j' : CompletedUnramifiedIntegers p u.K →+* R'}
    (ej : ∀ a, φ (j' (CharacterCase.CharacterBoundary.unr u.K a)) = j (CharacterCase.CharacterBoundary.unr u.K a)) (o : Off (atU f) (locTw 𝒯.π (cpt (y.map φ) u)) g) {s : Half u × ν → _}
    (H : IsCond (atU f) (locTw 𝒯.π (cpt (y.map φ) u)) fun i => nf ((locTw 𝒯.π (cpt (y.map φ) u)).map (atU f)) g (s i))
    (ne : r.xi t j (y.map φ) f (fun i => nf ((locTw 𝒯.π (cpt (y.map φ) u)).map (atU f)) g (s i)) ≠ 0) :
    ∃ d : Conds B F ν (𝔸 R' 𝒯.G), (∀ v ≠ u, d v = (away t j' y).map (algebraMap _ _) v) ∧ IsCycles (inc _ _) (r.rep y) d ∧
      (∀ v, IsCond ((f.comp (measureRingMap φ)).comp (inc _ _)) (cpt (r.rep y) v) (d.map (f.comp (measureRingMap φ)) v)) ∧
      xi ((f.comp (measureRingMap φ)).comp (inc _ _)) (r.rep y) T (d.map (f.comp (measureRingMap φ))) ≠ 0 := by
  rw [Ne, xi_iff r h φ rfl ej o H, loc_map, CentreLocalConditions.map_map, atU_comp_mapCoeff, Retr.xi, ← Det.conds_map] at ne
  rw [loc_map] at o
  replace H := o.comp.lift (loc_cont h) _ (loc_map φ) (loc_cont (Det.small_map φ h)) rfl H
  rw [atU_comp_mapCoeff] at H
  generalize f.comp (measureRingMap φ) = f' at ne H ⊢
  have a := isAway t j' r h
  have e (d : Conds B F ν _) (c) : Conds.map f' (Function.update d u c) = Function.update (d.map f') u fun i => (c i).map f' :=
    Function.eq_update_iff.2 ⟨by unfold Conds.map; rw [Function.update_self], fun v n => by unfold Conds.map; rw [Function.update_of_ne n]⟩
  refine ⟨Function.update ((away t j' y).map (algebraMap _ _)) u fun i => nf ((cpt (r.rep y) u).map (inc _ _)) g (s i),
    fun v n => Function.update_of_ne n .., fun v => ?_, ?_⟩
  · obtain rfl | n := eq_or_ne v u
    · rw [Function.update_self]; exact fun i => nf_cyc ((cpt (r.rep y) v).map (inc _ _)) g (s i)
    rw [Function.update_of_ne n]; exact (a v n).cycle
  simp only [e, nf_map₂, map_here]
  exact ⟨a.cond H, ne⟩

end ArtinAllFields.EF.Companions₂.CentreLocalConditions
