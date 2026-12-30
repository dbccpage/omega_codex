import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.ArcPolynomials
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.BoundaryTwist.AnticyclotomicHomomorphism
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Exponent.Characters
noncomputable section
namespace ArtinSoluble.L.SliceTheory.SliceInductiveStep
open Function Charts
open G (Spec Full SkewPair polys rk deg Distinct part)
open G.TwistRankBound (Sp)
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O K ι κ σ : Type} [CommRing O] [Field K]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe}
  {y : Gen X} {z : σ → Marked p} {T : SliceModulus D}

def mask (P : σ ⊕ σ → ℤ) (v : σ → K) : ι ⊕ σ ⊕ σ → K := Sum.elim 0 fun i => P i * Sum.elim v (-v) i

def Apart (r : ℕ) (a : Bool → Bool → Finset ι → K) : Prop := ¬ G.InC r (fun t => a t t).uncurry ∧ ∀ t, a false t ≠ a true t

open G.TwistRankBound in
theorem sep_alg [IsAlgClosed K] [Uncountable K] (two : (2 : K) ≠ 0) {r} (hr : Even r) (en : G.enough r ≤ Fintype.card ι)
    (c : Bool → Finset (ι ⊕ σ ⊕ σ) → K) (full : Full (Sum.map id Sum.swap) r c.uncurry) : ∃ v, (∀ P t, G.ev (c t) (mask P v) ≠ 0) ∧
    ∀ (P : Bool → σ ⊕ σ → ℤ) i, P false (.inl i) = 1 → P true (.inl i) = 0 → ∀ (Ω : Type) [Field Ω] (S : Sp Ω K) (a : Bool → Bool → Finset ι → Ω),
      (∀ e t J, S.R (a e t J) (part Sum.inl (G.slope (c t) (mask (P e) v)) J)) → Apart r a := by
  obtain ⟨U, hU⟩ := G.exists_univ two (invol_sum (I := ι) Bool.not_not) r
  let π : ι ⊕ σ ⊕ σ → ι ⊕ Bool := Sum.map id Sum.isRight
  have hπ : ∀ a, π (Sum.map id Sum.swap a) = Sum.map id not (π a) := by rintro (_ | _ | _) <;> rfl
  obtain ⟨v, gen⟩ := G.exists_generic (σ' := σ) c.uncurry
  choose S hS using fun w => Sp.of_spec (gen K _ w (full (fun t => (U t).submatrix π π)
    ⟨fun t a b => by simp only [Matrix.submatrix_apply, hπ, hU.skew t _ _], (Matrix.rank_submatrix_le (G.diff U) π π).trans hU.rank⟩))
  have s1 (w t J) : (S w).R (c t J) (pminor ((U t).submatrix π π) J) := hS w (.inl (t, J))
  have s2 (w P) : ∀ i : ι ⊕ σ ⊕ σ, (S w).R (mask P v i) (mask P w i) :=
    Sum.rec (fun _ => .zero) fun i => (Sp.R.int _).mul (rel_anti_of_rel (Q := ι) (fun i => hS w (.inr i)) (.inr i))
  refine ⟨v, fun P t => (Sp.ev (s1 0 t) (s2 0 P)).ne_zero ?_, fun P i p1 p0 Ω _ S₀ a ha => ?_⟩
  · rw [show (mask P 0 : ι ⊕ _ → K) = 0 by ext (_ | _) <;> simp [mask]]; simp [G.ev, zero_pow_eq]
  let f (b : Bool) : σ ⊕ σ := cond b (.inr i) (.inl i)
  let m (e b : Bool) : ℤ := P e (f b) * cond b (-1) 1
  have key (s : K) (n : ∀ e (m : Bool → ℤ), (den (U e) fun y => m y * s).det ≠ 0) :
      ∃ S : Sp Ω K, ∀ e t J, S.R (a e t J) (pminor (sl (U t) fun y => m e y * s) J) := by
    refine (G.Can.sp_comp S₀ (S (Pi.single i s))).imp fun _ h e t J => h (ha e t J) ?_
    have inj : Injective (Sum.map (id : ι → ι) f) := injective_id.sumMap (by simp [f])
    have z : ∀ j ∉ Set.range (Sum.map (id : ι → ι) f), mask (P e) (Pi.single i s) j = 0 := by
      rintro (_ | _ | _) <;> simp +contextual [mask, f]
    have e1 : part (Sum.map id f) (pminor ((U t).submatrix π π)) = pminor (U t) := by
      rw [G.part_pminor_eq_pminor_submatrix inj]; congr 1; ext (_ | _ | _) (_ | _ | _) <;> rfl
    have e2 : mask (P e) (Pi.single i s) ∘ Sum.map id f = Sum.elim (0 : ι → K) fun y => m e y * s := by ext (_ | _ | _) <;> simp [mask, m, f]
    rw [pminor_sl (n _ _), ← e1, ← e2, slope_part inj _ z, part_part]
    exact Sp.slope (s1 _ t) (s2 _ _) (by rw [← G.ev_part inj _ z, e1, e2, ev_eq]; exact n _ _) _
  have no := mt (slopes_eq two Bool.not_not hr ⟨en, by unfold G.enough at en; simp; omega⟩ hU m · false) (by simp [m, f, p1, p0])
  refine ⟨fun a => no fun s n => ?_, fun e a => no fun s n => ?_⟩ <;> obtain ⟨S, hS⟩ := key s n
  · exact inC_of_spec a (S.spec fun x => hS x.1 x.1 x.2)
  have q := fun J => (hS false e J).unique (hS true e J) (congrFun a J)
  refine (congrArg (G.InC _) ?_).mp (inC_polys_of_rank_le (r := r) (G := fun b => sl (U b) fun y => m (!e) y * s) ?_)
  · ext ⟨b, J⟩; cases e <;> cases b <;> simp only [polys, Bool.not_false, Bool.not_true, q]
  · rw [G.diff, sl_sub (n _ _) (n _ _)]
    exact (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_mul_le_left _ _).trans hU.rank)

open Classical in
theorem Arc.reduced {v : σ → y.V.O} (A : Arc M y z (y.V.inc ∘ v)) (s : (⊤ : D.Layer).Splits Q)
    (ne : ∀ P t, G.ev (y.V.red ∘ (M.sys t false .K).poly y.x.tw (lines Q z)) (mask P (y.V.red ∘ v)) ≠ 0) :
    ∃ S : Sp A.Ω y.V.κ, ∀ η, At false .K y.x η (lnK Q) → (∀ q : Q, η q.1.φ = 1) → ∀ t, (M.sys t false .K).val (A.x.to .K (A.j ∘ η)) ≠ 0 ∧
      ∀ J, S.R (M.A t false .K A.x (A.j ∘ η) (lnK Q) J) (part Sum.inl (G.slope (y.V.red ∘ (M.sys t false .K).poly y.x.tw (lines Q z))
        (mask (fun i => if η (pairs D z i).φ = 1 then 1 else 0) (y.V.red ∘ v))) J) := by
  let S : Sp y.Ω y.V.κ := ⟨_, y.V.inc, y.V.red, Subtype.val_injective, fun a => (y.V.isUnit_iff a).2⟩
  refine (G.Can.sp_comp A.S S).imp fun _ c η h one t => ?_
  obtain ⟨I, _, e, he⟩ : ∃ (I : Type) (_ : Fintype I) (e : I ↪ σ ⊕ σ), ∀ i, η (pairs D z i).φ = 1 ↔ ∃ a, e a = i :=
    ⟨{i // η (pairs D z i).φ = 1}, inferInstance, .subtype _, fun i => ⟨fun h => ⟨⟨i, h⟩, rfl⟩, fun ⟨a, e⟩ => e ▸ a.2⟩⟩
  set P : σ ⊕ σ → ℤ := fun i => if η (pairs D z i).φ = 1 then 1 else 0
  let E := (Embedding.refl Q).sumMap e
  have s1 (J) : S.R ((y.V.inc ∘ (M.sys t false .K).poly (y.x.to .K η) (Sum.elim (fun q : Q => q.1.toMarked) fun i => pairs D z (e i))) J)
      (part E (y.V.red ∘ (M.sys t false .K).poly y.x.tw (lines Q z)) J) := ⟨_, rfl, by
    have th := A.through_all s h t
    rw [← SliceEulerFactors.poly_map (A.through s h one e he t) (A.laws.isUnit A.reg t h) y.V.red, ← h.to_map, to_K,
      KuriharaNumbers.BoundaryTwist.mul_congr (η := y.V.red ∘ η) (η' := 1) _ fun g m => red_root (SliceEulerFactors.fin_pow h.fin m).choose_spec, KuriharaNumbers.BoundaryTwist.mul_one,
      show Sum.elim (fun q : Q => q.1.toMarked) (fun i => pairs D z (e i)) = lines Q z ∘ E from funext (Sum.rec (fun _ => rfl) fun _ => rfl)]
    refine (SliceEulerFactors.poly_map (th.comp E) (A.reg t false) y.V.red J).trans ?_
    rw [KuriharaNumbers.Sys.poly, th.kuriharaNumber_comp, Finset.map_eq_image]; rfl⟩
  have s2 : ∀ i, S.R (Sum.elim (0 : Q → y.Ω) (fun i => Sum.elim (y.V.inc ∘ v) (-y.V.inc ∘ v) (e i)) i) ((mask P (y.V.red ∘ v) ∘ E) i) :=
    Sum.rec (fun _ => .zero) fun i => by
      simpa [mask, E, P, he, SliceInductiveStep.anti] using rel_anti_of_rel (Q := Q) (S := S) (v := y.V.inc ∘ v) (w := y.V.red ∘ v) (fun i => ⟨v i, rfl, rfl⟩) (.inr (e i))
  have s3 : ∀ i ∉ Set.range E, mask P (y.V.red ∘ v) i = 0 := by rintro (_ | _) <;> simp +contextual [mask, E, P, he]
  have n := (G.ev_part E.injective _ s3).trans_ne (ne P t)
  refine (A.moving s h one e he t rfl rfl ((Sp.ev s1 s2).ne_zero n)).imp_right fun k J => c (k J) ?_
  have := Sp.slope s1 s2 n (J.image .inl)
  rwa [G.TwistRankBound.slope_part E.injective _ s3, part.eq_1 E, Finset.image_image] at this

theorem anti_up {x : Pt X O} (a : x.Anti) {S : LagrangianBundles.Lev D} (le : S.S ⊆ x.T.S) :
    ∃ (U : LagrangianBundles.Lev D) (_ : S.S ⊆ U.S) (h : U.S ⊆ x.T.S) (j : _ →+* O), x.f = j.comp (proj X h) := by
  obtain ⟨U, h, j, e⟩ := a
  obtain ⟨V, a, b, c⟩ : ∃ V, U ≤ V ∧ S ≤ V ∧ V.S ⊆ x.T.S := ⟨U ⊔ S, le_sup_left, le_sup_right, Set.union_subset h le⟩
  exact ⟨V, b, c, j.comp (LagrangianBundles.Lev.res X.Λ a), by rw [RingHom.comp_assoc, SliceDominantTwists.res_proj, e]⟩

theorem ch_comp_proj_eq {U : LagrangianBundles.Lev D} (h : U.S ⊆ T.lv.S) (j : _ →+* O) (g : D.GK) :
    KuriharaNumbers.BoundaryTwist.ch ⟨T.lv, j.comp (proj X h)⟩ g = j (U.edge.univ X.Λ (D.toT U.S g)) := by
  have (f : _ →+* O) : KuriharaNumbers.BoundaryTwist.ch (B := D.B) ⟨T.lv, f⟩ g = f (algebraMap _ _ (Iwasawa.of X.Λ (cl D.K T.lv.S g))) := rfl
  rw [this, RingHom.comp_apply, proj, SliceDominantTwists.map_algebraMap_iwasawa, Iwasawa.push_of, cl_coe, SliceDominantTwists.classToTorus_map_toCl]
  exact congrArg j rfl

theorem anti_mul {x : Pt X O} (a : x.Anti) {S : LagrangianBundles.Lev D} (le : S.S ⊆ x.T.S) (ν : D.T S.S →* O) {k : ℕ} (pw : ∀ g, ν g ^ p ^ k = 1)
    {η : 𝔾 p → O} (e : ∀ g : D.GK, η g = ν (D.toT S.S g)) : x.tw.T.IsFin η ∧ Pt.Anti ⟨x.T, (x.tw.mul η).f⟩ := by
  refine ⟨⟨ν.comp ((D.classGroupToMinusQuotient S.S).comp (Cl.map le_rfl le)).toMonoidHom, k, MonoidHom.ext fun _ => pw _, fun g m => ?_⟩, ?_⟩
  · rw [cl_of_mem m, e ⟨g, m⟩]; exact congrArg ν (SliceDominantTwists.classToTorus_map_toCl le _)
  obtain ⟨U, sub, h, j, eq⟩ := anti_up a le
  obtain ⟨j', ak, ch⟩ := Edge.exists_akin j (ν.comp (Tor.map _ D.c sub).toMonoidHom) (k := k) (MonoidHom.ext fun _ => pw _)
  have key (f f') (q : x.f = f) (a : Edge.Akin f' f) (b : ∀ g : D.GK, KuriharaNumbers.BoundaryTwist.ch ⟨x.T.lv, f'⟩ g = KuriharaNumbers.BoundaryTwist.ch ⟨x.T.lv, f⟩ g * η g) : (x.tw.mul η).f = f' := by
    subst q; exact KuriharaNumbers.BoundaryTwist.IsMul.eq ⟨fun g m => b ⟨g, m⟩, a⟩
  refine ⟨U, h, j', key _ (j'.comp (proj X h)) eq (ak.comp (isHom_proj h)) fun g => ?_⟩
  rw [ch_comp_proj_eq, ch_comp_proj_eq, ch, e]
  exact congrArg (_ * ν ·) (by simp)

theorem exists_nu (y : Gen X) {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] {k} {g : Fin (p ^ k) → Γ} (h : IsFreeFamily p g) :
    ∃ ν : Γ →* y.V.O, (∀ a, ν a ^ p ^ k = 1) ∧ (∀ u, u ^ p ^ k = 1 → ∃ i, ν (g i) = u) ∧ Nat.card (rootsOfUnity (p ^ k) y.V.O) = p ^ k := by
  obtain ⟨ζ, pr⟩ : ∃ ζ : y.V.O, IsPrimitiveRoot ζ (p ^ k) :=
    let ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot y.Ω (p ^ k)
    ⟨⟨ζ, by rw [← y.V.O.valuation_le_one_iff, ← pow_le_one_iff (NeZero.ne (p ^ k)), ← map_pow, h.1, map_one]⟩,
      .of_map_of_injective (f := y.V.inc) h Subtype.val_injective⟩
  choose π a b using h
  let c := (AddChar.zmodChar _ pr.1).compAddMonoidHom (PadicInt.toZModPow k).toAddMonoidHom
  refine ⟨c.toMonoidHom.comp (∏ i, (π i).toMonoidHom ^ i.1), fun a => (pow_right_comm ζ _ _).trans (by rw [pr.1, one_pow]), fun u e => ?_,
    by simpa using pr.card_rootsOfUnity⟩
  obtain ⟨i, lt, rfl⟩ := pr.eq_pow_of_pow_eq_one e
  refine ⟨⟨i, lt⟩, ?_⟩
  rw [MonoidHom.comp_apply, MonoidHom.finset_prod_apply, Fintype.prod_eq_single ⟨i, lt⟩ fun j n => by simp [b _ _ n.symm]]
  have : c i = ζ ^ i := by simpa [c] using AddChar.zmodChar_apply' pr.1 i
  simp [a, this]

open G.Can.Exp.SliceExponent₂ (ch inflatedCharacter_apply inflatedCharacter_eq_one_of_mem isFin_inflatedCharacter map_sg_eq_one_of_pow_eq_one) in
set_option maxHeartbeats 500000 in
theorem sep_at (hM : M.Laws) (am : M.Ample) {L : D.Layer} (sf : L.Safe) (sp : L.Splits Q) (en : G.enough (rk D.toR D.K) ≤ Q.card)
    (k : ℕ) (g : D.GK) (hg : ↑g ∈ D.Kω) : ∀ᶠ y : Gen X in big X, y.x.Thru Q → ∀ η : Bool → L.Gal →* y.V.O, (∀ e g, η e g ^ p ^ k = 1) →
    η false (L.toGal g) ≠ η true (L.toGal g) → Apart (rk D.toR D.K) fun e t => y.V.inc ∘ M.A t false .K y.x (ofGal L (η e)) (lnK Q) := by
  have s : (⊤ : D.Layer).Splits Q := ⟨sp.1, fun q h _ m => L.le_Kω (sp.2 q h m)⟩
  obtain ⟨T, -, un⟩ := exists_sliceModulus_unramOutside ⊥ (lay sf)
  obtain ⟨z, pr, ln, hz⟩ := exists_pairs (P := fun v => ∀ φ : D.GK, v.IsFrob D.K φ → L.toGal g = L.toGal φ) (fun F h => by
    obtain ⟨v, φ, l, gd, n, I, f, -, e⟩ := G.exists_good_line (lay sf).is hg h
    exact ⟨v, n, l, gd, fun ψ fr => L.toGal_eq.2 (by simpa [mul_assoc] using mul_mem e (I (f.isFrob_iff.1 fr).1))⟩) T (p ^ k)
  obtain ⟨U, _, out, free, -⟩ := SliceBoundaryTwist.exists_char pr
  obtain ⟨y₀, le, an, r, ps, -, full⟩ := am ⟨⟨T.S ∪ U.S, T.lv.level.union U.level.1⟩, T.R_subset.trans Set.subset_union_left,
    fun w => Or.imp (T.cStable w) (U.cStable w), fun w => Or.rec (T.good w) fun a b => (U.good w a b).1⟩ Q _ z s
    ⟨pr.1, pr.2, fun i => Or.rec (pr.3 i) (out i).1, pr.4⟩ ln
  obtain ⟨v, ne, fin⟩ := sep_alg (Ring.two_ne_zero (by rw [ringChar.eq y₀.V.κ p]; exact D.p_ne_two)) (G.even_rk (D := D.toR) le_rfl) (by simpa using en)
    (fun t => y₀.V.red ∘ (M.sys t false .K).poly y₀.x.tw (lines Q z)) full
  obtain ⟨v, rfl⟩ := y₀.V.red_surjective.comp_left v
  obtain ⟨A⟩ := exists_arc hM an r pr ps (y₀.V.inc ∘ v)
  obtain ⟨S₀, red⟩ := A.reduced s ne
  obtain ⟨ν, pw, sur, card⟩ := exists_nu y₀ free
  obtain ⟨μ, hμ⟩ : ∃ μ : 𝔾 p → y₀.V.O, ∀ g : D.GK, μ g = ν (D.toT U.S g) := 
    ⟨_, Subtype.val_injective.extend_apply (fun g : D.GK => ν (D.toT U.S g)) fun _ => 1⟩
  have sub : U.S ⊆ y₀.x.T.S := fun _ m => le (Or.inr m)
  obtain ⟨f₀, a₀⟩ := anti_mul an sub ν pw hμ
  obtain ⟨f₁, a₁⟩ := anti_mul (η := A.j ∘ μ) (k := k) A.arc_twist_anticyclotomic (sub.trans A.arc.le) (A.j.toMonoidHom.comp ν)
    (fun g => by simpa using congrArg A.j (pw g)) fun g => congrArg A.j (hμ g)
  have μ1 (q : Q) : μ q.1.φ = 1 := by
    have := (SliceEulerFactors.twistCharacter_mul f₀ q.1.isDeep.isFrob.1).symm.trans (a₀.thru Q _ q.2)
    rwa [an.thru Q _ q.2, one_mul] at this
  obtain ⟨x, ax, eT, ex⟩ : ∃ x : Pt X A.Ω, x.Anti ∧ x.T = A.F.T ∧ x.tw = A.x.tw.mul (A.j ∘ μ) := ⟨_, a₁, rfl, rfl⟩
  filter_upwards [eventually_specialises_polynomials hM am ax (by rw [Pt.Near, ex, KuriharaNumbers.BoundaryTwist.coef_mul f₁]; exact A.near)] with y ⟨r, ε, e1, hε, S, hS⟩ th η pη nη
  obtain ⟨θ, pθ, hθ⟩ : ∃ θ : Bool → L.Gal →* y₀.V.Oˣ, (∀ e g, θ e g ^ p ^ k = 1) ∧ ∀ e g, ε (A.j (θ e g)) = η e g := by
    have pw (u : rootsOfUnity (p ^ k) y₀.V.O) : ∃ k : ℕ, A.j u.1 ^ p ^ k = 1 := ⟨k, by rw [← map_pow, (mem_rootsOfUnity' _ _).1 u.2, map_one]⟩
    let E : rootsOfUnity (p ^ k) y₀.V.O →* y.V.O := ⟨⟨fun u => ε (A.j u.1), by simpa⟩, fun u v => by simpa using (hε _ _ (pw u) (pw v)).1⟩
    let F := E.toHomUnits.codRestrict (rootsOfUnity (p ^ k) _) fun u => by rw [mem_rootsOfUnity, ← map_pow, show u ^ p ^ k = 1 from Subtype.ext u.2, map_one]
    let B := MulEquiv.ofBijective F (Injective.bijective_of_nat_card_le
      (fun u v e => Subtype.ext (Units.ext (A.j_inj ((hε _ _ (pw u) (pw v)).2 (congrArg (·.1.1) e))))) (by rw [card]; simpa using card_rootsOfUnity y.V.O (p ^ k)))
    let η' (e) := (η e).toHomUnits.codRestrict (rootsOfUnity (p ^ k) _) fun g => (mem_rootsOfUnity' _ _).2 (pη e g)
    exact ⟨fun e => (Subgroup.subtype _).comp (B.symm.toMonoidHom.comp (η' e)), fun e g => (B.symm _).2, fun e g => congrArg (·.1.1) (B.apply_symm_apply (η' e g))⟩
  obtain ⟨i, hi⟩ := sur (θ false (L.toGal g)⁻¹) (congrArg Units.val (pθ _ _))
  have vi (e) : (μ * ch (θ e)) (pairs D z (.inl i)).φ = 1 ↔ (θ false (L.toGal g) : y₀.V.O) = θ e (L.toGal g) := by
    have f := (pr.deep i).isFrob
    rw [pairs, Sum.elim_inl, Pi.mul_apply, hμ ⟨_, f.1⟩, hi, inflatedCharacter_apply _ f.1, ← hz i ⟨_, f.1⟩ f, map_inv, Units.inv_mul_eq_one]
  obtain ⟨S', cp⟩ := G.Can.sp_comp S S₀
  refine fin (open Classical in fun e i => if (μ * ch (θ e)) (pairs D z i).φ = 1 then 1 else 0) i (if_pos ((vi _).2 rfl))
    (if_neg fun e => nη (by rw [← hθ, (vi _).1 e, hθ])) _ S' _ fun e t J => ?_
  have h : At false .K y₀.x (ch (θ e)) (lnK Q) :=
    { SliceDominantTwists.atK s (an.thru Q) false with fin := isFin_inflatedCharacter le_rfl _ (fun w n => un w fun m => n (le (Or.inl m))) (.inl (map_sg_eq_one_of_pow_eq_one (pθ e))) }
  have k := red (μ * ch (θ e)) { h with fin := f₀.mul h.fin } (fun q => by
    rw [Pi.mul_apply, μ1, inflatedCharacter_eq_one_of_mem _ (sp.2 _ q.2 ⟨q.1.isDeep.isFrob.mem_D, q.1.isDeep.isFrob.1⟩), mul_one]) t
  have eq : x.to .K (A.j ∘ ch (θ e)) = A.x.to .K (A.j ∘ (μ * ch (θ e))) := by rw [to_K, to_K, ex, KuriharaNumbers.BoundaryTwist.mul_mul f₁ (A.atX h).fin, map_comp_mul]
  have l := hS Q t false .K (A.j ∘ ch (θ e)) (lnK Q) { SliceDominantTwists.atK s (ax.thru Q) false with fin := eT ▸ (A.atX h).fin } (fun q => th _ q.2) (by rw [eq]; exact k.1)
  rw [hM.A_congr (η' := ofGal L (η e)) (W' := lnK Q) y.near l.1 t (fun g m => by rw [comp_apply, comp_apply, inflatedCharacter_apply _ m, hθ]; exact dif_pos m)
    fun _ => ⟨rfl, Place.mem_prime_self _ _⟩]
  refine cp (l.2 J) ((congrArg (S₀.R · _) ?_).mpr (k.2 J))
  classical
  unfold Meas.A
  rw [eq]; exact if_congr (forall₂_congr fun q _ => by rw [mark_K, comp_apply, comp_apply, Pi.mul_apply, μ1, one_mul]) rfl rfl

end ArtinSoluble.L.SliceTheory.SliceInductiveStep
