import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.ArcDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Lift
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Restriction
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Site
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Local.Characters
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.Main
noncomputable section
namespace ArtinAllFields.EisensteinLadder.ArcFlags
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃ PowerSeries
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R R' Ω Γ : Type} [CommRing O] [IsCoef p O] [CommRing R] [CommRing R'] [Field Ω]
  {Th : Theory E O} {n m : ℕ} {A : Set (Place p)} {S : F.Lev}

theorem mul_eq {s : R} (a b : Cone (n + 1) s) : (a * b).m = triangularAlgebraMul (Pi.mulSingle (.last n) s) a.m b.m := by
  ext i k
  rw [Cone.mul_m, orderMul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, Gal.cst, Fintype.prod_eq_single (Fin.last n) (by simp +contextual), Pi.mulSingle_eq_same]
  exact congrArg (· * _) (if_congr (by simp only [Same, Fin.ext_iff, Fin.val_last]; omega) rfl rfl)

theorem flat_hom (t : Fin (n + 1) → R) {s : R} (h : t (.last n) = s) : ∃ φ : Ot t →ₐ[R] Cone (n + 1) s, ∀ y, (φ (Ot.of t y)).m = flat t y := by
  let u := Function.update t (.last n) 1
  have e := Lo.toMat_omul_mul_right (Pi.mulSingle (.last n) s) u
  rw [show Pi.mulSingle (Fin.last n) s * u = t from funext fun j => by by_cases c : j = .last n <;> simp [u, c, h]] at e
  exact ⟨.ofLinearMap ⟨⟨fun y => ⟨toMat u y⟩, fun a b => Cone.ext ((toMatLin u).map_add a b)⟩, fun a b => Cone.ext ((toMatLin u).map_smul a b)⟩
    (Cone.ext (toMat_one u)) fun a b => Cone.ext (by rw [mul_eq]; exact e a b), fun _ => rfl⟩

theorem map_flat (f : R →+* R') (t : Fin (n + 1) → R) (y) : (flat t y).map f = flat (f ∘ t) (y.map f) := by
  rw [flat, map_toMat, Function.comp_update, map_one, flat]

theorem trace_toMat (t : Fin n → R) (y) : (toMat t y).trace = y.trace := by simp [Matrix.trace, toMat_apply]

theorem span_iff (y : Γ → Mat n Ω) : Submodule.span Ω (.range y) = ⊤ ↔ ∃ f, frameDet (fun g (a : Full n) => y g a.1 a.2) f ≠ 0 := by
  let b : Module.Basis (Full n) Ω (Mat n Ω) := .ofEquivFun (LinearEquiv.curry Ω Ω _ _).symm
  have e (f) : frameDet (fun g (a : Full n) => y g a.1 a.2) f = b.det (y ∘ f) := by rw [b.det_apply, ← Matrix.det_transpose]; rfl
  simp only [e, ← isUnit_iff_ne_zero, ← b.is_basis_iff_det]
  refine ⟨fun h => ?_, fun ⟨f, _, h⟩ => top_unique (h.ge.trans (Submodule.span_mono (Set.range_comp_subset_range ..)))⟩
  obtain ⟨κ, f, -, s, l⟩ := exists_linearIndependent' Ω y
  have i := b.indexEquiv (.mk l (s.trans h).ge)
  exact ⟨f ∘ i, l.comp i i.injective, by rw [← Function.comp_assoc, i.surjective.range_comp, s, h]⟩

theorem above_loc {P : GPt F (n + 1) R} {x : Pt O (S.Tor (n + 2)) R} (h : P.Above x) (uni : ∀ v, IsUni (!up v) (P.k v)) {v} (hv : v ∈ S.primes) (g : Dec v) :
    (P.x g).y.trace = ∑ i, Lo.localChar x v i g ∧ (P.t (.last n) = 0 → (P.x g).y (.last _) (.last _) = Lo.localChar x v (.last _) g) := by
  obtain ⟨u, k, hk, e⟩ : ∃ u k, IsUni u k ∧ ∀ i, triangularAlgebraMul P.t (triangularAlgebraMul P.t (uinv P.t k) (P.x g).y) k i i = Lo.localChar x v i g := by
    by_cases w : Wild v
    exacts [⟨_, _, uni v, h.wild v w g g.2⟩, let ⟨k, a, b⟩ := h.tame v hv w; ⟨_, k, a, (b g g.2).2⟩]
  have key (φ : Mat (n + 1) R → R) (c : ∀ a b, φ (triangularAlgebraMul P.t a b) = φ (triangularAlgebraMul P.t b a)) (y) : φ y = φ (triangularAlgebraMul P.t (triangularAlgebraMul P.t (uinv P.t k) y) k) := by
    rw [c, ← orderMul_assoc, show triangularAlgebraMul P.t k (uinv P.t k) = 1 from congrArg El.y (hk.uinv P.t).2.2, one_orderMul]
  simp only [← e]
  exact ⟨key Matrix.trace (fun a b => by rw [← trace_toMat P.t, toMat_orderMul, Matrix.trace_mul_comm, ← toMat_orderMul, trace_toMat]) _,
    fun z => key (· (.last _) (.last _)) (fun a b => by rw [InitialPoints₂.omul_last_last z, InitialPoints₂.omul_last_last z, mul_comm]) _⟩

variable (H : Hyp Th n) (σ : Site Th n A S)

theorem exists_rep (f : σ.𝒜.A →+* R) {s} (h : f (σ.𝒜.P.t (.last n)) = s) :
    ∃ r : F.G →* Cone (n + 1) s, ∀ g, (r g).m = (flat σ.𝒜.P.t (σ.𝒜.P.x g).y).map f :=
  let ⟨φ, e⟩ := flat_hom σ.𝒜.P.t rfl
  ⟨⟨⟨fun g => Cone.map f h (φ (Ot.of _ (σ.𝒜.P.x g).y)), by simp [σ.isLocPt.one]⟩, by simp [σ.isLocPt.mul]⟩, by simp [e]⟩

theorem chainPt : IsChainPt σ.Γ.x.centre := ⟨σ.Γ.ready.base.f1, σ.Γ.ready.deep, σ.Γ.ready.large, σ.Γ.generic.1.1, σ.Γ.generic.2.1⟩

theorem c_last : σ.Γ.c (σ.𝒜.P.t (.last n)) = 0 := σ.Γ.cmp.last

include H

theorem nonempty : Nonempty σ.Arc := by
  obtain ⟨_, _⟩ := σ.domain_C
  obtain ⟨Ω, _, ι, inj⟩ : ∃ (Ω : Type) (_ : Field Ω) (ι : σ.Γ.C →+* Ω), Function.Injective ι := ⟨_, inferInstance, _, IsFractionRing.injective _ (FractionRing σ.Γ.C)⟩
  have := charZero_of_injective_ringHom inj
  obtain ⟨_, -, ne⟩ := σ.domain_X H
  obtain ⟨arc, c, t⟩ := exists_arc (mem_nonZeroDivisors_of_ne_zero ne) (ι.comp σ.Γ.j) (fun _ => (map_eq_zero_iff ι inj).trans (σ.j_eq_zero H)) (ι (σ.Γ.diamondElement₂ σ.Γ.a))
  obtain ⟨x, e⟩ := exists_rep σ (ι.comp σ.Γ.c) (s := 0) (by simp [c_last])
  let Q (g : F.G) (f) := ∃ w, FrobIs S w g ∧ f = -(Th.hecke σ.Γ.x (F.prime w)).coeff 1
  have cj (g h f) : Q (g * h) f → Q (h * g) f := fun ⟨w, a, b⟩ => ⟨h.1 • w, by simpa [mul_assoc] using a.smul h.2, by rwa [F.prime_eq_iff.2 ⟨h, h.2, rfl⟩]⟩
  refine ⟨⟨ι, inj, arc, c, t, x, e, fun g => Classical.epsilon (Q g), fun g h => congrArg _ (funext fun f => propext ⟨cj g h f, cj h g f⟩),
    fun g h k => congrArg _ ?_, fun g => Classical.epsilon_spec (p := Q g) (let ⟨w, _, h⟩ := exists_frobIs S g.2; ⟨_, w, h, rfl⟩)⟩⟩
  simp only [Q, FrobIs, Subgroup.coe_mul, mul_inv_rev, mul_assoc, mul_mem_cancel_left (inv_mem k)]

theorem above : (σ.𝒜.P.map σ.Γ.c).Above (σ.Γ.x.map σ.Γ.j) := (σ.Γ.above H.one (H.ih (chainPt σ).f1 (chainPt σ).deep (chainPt σ).large n le_rfl)).1

variable {σ} (a : σ.Arc)

theorem coeff_eq {f} (h : σ.t ^ m ∣ f) : coeff m (a.arc f) = a.ι (σ.Γ.lead m f) := by
  obtain ⟨f, rfl⟩ := h
  rw [σ.lead_eq H, map_mul, map_pow, a.arc_t, mul_pow, ← map_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  simp [a.const, mul_comm]

theorem dvd_iff {f} : X ^ m ∣ a.arc f ↔ σ.t ^ m ∣ f := by
  refine ⟨fun h => ?_, fun h => .trans (by simp [a.arc_t, mul_pow]) (map_dvd a.arc h)⟩
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨f, rfl⟩ := ih ((pow_dvd_pow _ m.le_succ).trans h)
    have z := X_pow_dvd_iff.1 h m m.lt_succ_self
    rw [coeff_eq H a (dvd_mul_right ..), map_eq_zero_iff _ a.inj, σ.lead_eq H] at z
    rw [pow_succ]
    exact mul_dvd_mul_left _ ((σ.j_eq_zero H).1 ((σ.Γ.isUnit.pow m).mul_left_eq_zero.1 z))

omit H in
theorem tr_loc {d} (h : CycAt Th σ.Γ.x d) {v} (hv : v ∈ S) {g : F.G} (hg : ↑g ∈ v.D) : d ∣ a.tr g - ∑ i, (σ.Γ.x.chr (S.emb i (S.loc v g))).1 := by
  obtain ⟨w, f, e⟩ := a.hecke g
  have := (h.loc v hv w g hg f).neg_right
  rwa [Fld.Lev.locPoly, Lo.coeff_prod, neg_sub', neg_neg, ← e] at this

theorem T_loc (h : CycAt Th σ.Γ.x (σ.t ^ m)) {v} (hv : v ∈ S.primes) (g : Dec v) : X ^ m ∣ a.T g - ∑ i, a.arc (Lo.localChar σ.Γ.x v i g) := by
  rw [Site.Arc.T, ← map_sum, ← map_sub, dvd_iff H]; exact tr_loc a h (S.mem_primes.1 hv) g.2

omit H in
theorem distinct {v} (hv : v ∈ S.primes) : ∃ g, Function.Injective fun i => constantCoeff (a.arc (Lo.localChar σ.Γ.x v i g)) :=
  (Lo.exists_distinct (chainPt σ) hv).imp fun g h i k e => h (by
    simp only [← Lo.res_localChar (BaseChange₃.hypU_of_full σ.Γ.ready.large.toFull) (chainPt σ).seed hv, a.const] at e ⊢
    exact (ResidueField.map σ.Γ.j).injective (congrArg (residue _) (a.inj e)))

omit H in
theorem t_ne (j) : Function.update (a.ι.comp σ.Γ.c ∘ σ.𝒜.P.t) (.last n) 1 j ≠ 0 := by
  refine Fin.lastCases (by simp) (fun j z => σ.notMem_ideal.2.2.2 j ((σ.dvd_c_iff p).1 ?_)) j
  rw [show σ.Γ.c (σ.𝒜.P.t j.castSucc) = 0 from a.inj (by simpa using z)]; exact dvd_zero _

theorem isArc (h : CycAt Th σ.Γ.x (σ.t ^ m)) : IsArc a.x a.T m := by
  refine ⟨(span_iff fun g => (a.x g).m).1 ?_, fun g h => congrArg a.arc (a.trace g h), fun g => ?_, ?_⟩
  · simp only [a.x_eq, map_flat]; exact Lo.span_toMat (Lo.span_map (above H σ).span a.ι) fun j => (t_ne a j).isUnit
  · obtain ⟨w, ⟨o, φ, f, k⟩, e⟩ := a.hecke g
    have := congrArg (·.coeff 1) (σ.map_hecke H o (φ := g * ⟨_, pKer_le k⟩) (by simpa using f))
    simp only [Polynomial.coeff_map, Matrix.coeff_charpolyRev_eq_neg_trace, GPt.mat_map] at this
    rw [Site.Arc.T, a.const, e, map_neg, this, a.x_eq, GPt.mat, σ.isLocPt.mul, groupMul_y_eq_algebraMul, y_of_pKer σ.isLocPt (g := ⟨_, pKer_le k⟩) k]
    simp [Matrix.trace, flat, toMat_apply]
  obtain ⟨w, hw, -⟩ := BaseChange₃.exists_deep σ.Γ.ready.large.toFull
  obtain ⟨g, i⟩ := distinct a (S.prime_mem_primes.2 hw)
  exact ⟨g, _, i, fun k => by simpa only [map_pow, Subgroup.coe_pow] using T_loc H a h (S.prime_mem_primes.2 hw) (g ^ k)⟩

end ArtinAllFields.EisensteinLadder.ArcFlags
