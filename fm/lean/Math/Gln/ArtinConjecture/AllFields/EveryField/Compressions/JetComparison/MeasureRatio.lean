import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.OrdinaryRatio
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.Jets
noncomputable section
namespace ArtinAllFields.EF.Rat.JetComparison
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open LocalAtP.NearRatio (xQ xQ_eq_map_dat_Q xQ_comp_toK map_tQ_eq)
open scoped Classical TensorProduct Polynomial ArtinAllFields.EF.LocalAtP.NearRatio
variable {p : ℕ} [Fact p.Prime] {O B : Type} [CommRing O] [CommRing B] [Algebra O B] {D : Setting p} {n : ℕ} {S : D.K.Lev}
  {E E' : LocalAtP.Scal O} {R R' : ArtinLocalAlgebra E.κ} {R₁ : ArtinLocalAlgebra E'.κ} {α : E.Λ}

theorem unit_iff (x : Tay E B R) {a} : IsUnit (x.f a) ↔ x.pt a ≠ 0 := by rw [Lat.unit_iff_r, x.res]; simp
theorem pt_zero (x : Tay E B R) {a} (h : x.f a = 0) : x.pt a = 0 := by simpa [h] using unit_iff x (a := a)
theorem unit_of_le {x : Tay E B R} {y : Tay E' B R₁} (l : y.ker ≤ x.ker) {a} (h : x.pt a ≠ 0) : IsUnit (y.f a) := Lat.unit_iff_r.2 fun z => by
  obtain ⟨e, z⟩ := Form.nil_of_r z
  simpa [h] using pt_zero x (l (x := a ^ e) (by simpa using z))
theorem kill (x : Tay E B R) {u r} (h : IsUnit (x.f u)) (m : u * r ∈ x.ker) : r ∈ x.ker := h.mul_right_eq_zero.1 ((map_mul ..).symm.trans m)

theorem frac_eq {a b c d : B} (u : IsUnit b) (v : IsUnit d) : a * Ring.inverse b = c * Ring.inverse d ↔ a * d = c * b := by
  rw [Ring.eq_mul_inverse_iff_mul_eq _ _ _ v, eq_comm, mul_right_comm, Ring.eq_mul_inverse_iff_mul_eq _ _ _ u, eq_comm]
theorem minor_iff {a b c d s t : B} (u : IsUnit (s * b)) (v : IsUnit (t * d)) :
    s * a * Ring.inverse (s * b) = t * c * Ring.inverse (t * d) ↔ a * d = c * b := by
  rw [frac_eq u v, mul_mul_mul_comm, mul_mul_mul_comm t, mul_comm t]
  exact ((isUnit_of_mul_isUnit_left u).mul (isUnit_of_mul_isUnit_left v)).mul_right_inj

def vl {ι : Type} (u : B) (θ : ι → B) (x : Tay E B R) (c : ι) : R := x.f (θ c) * Ring.inverse (x.f u)
theorem vl_map_eq_comp {ι : Type} {u : B} (θ : ι → B) {x : Tay E B R} (h : x.pt u ≠ 0) (f : R →ₐ[E.κ] R') : vl u θ (x.map f) = f ∘ vl u θ x := funext fun _ =>
  ((Ring.eq_mul_inverse_iff_mul_eq _ _ _ ((unit_iff (x.map f)).2 h)).2 ((map_mul f _ _).symm.trans (congrArg f (Ring.inverse_mul_cancel_right _ _ ((unit_iff x).2 h))))).symm

variable [IsScal p O]

theorem factor {σ : Type} {I J : Ideal (Ser O σ)} (_ : IsCNL (_ ⧸ I)) (l : I ≤ J) (ne : J ≠ ⊤) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (π : Ser O σ →ₐ[O] B), IsLocalHom π ∧ Function.Surjective π ∧ (p : B) ∈ maximalIdeal B ∧ RingHom.ker π = J ∧
      ∀ {E : LocalAtP.Scal O} {R} (x : Tay E _ R), IsLocalHom x.pt → J ≤ x.ker → ∃ y : Tay E B R, IsLocalHom y.pt ∧ y.comp π = x := by
  have := Fact.mk ne
  have := Ideal.Quotient.nontrivial_iff.2 ne
  have i : IsLocalHom (Ideal.Quotient.mkₐ O J) := RankInduction₂.Rep.localMkₐ
  have su := Ideal.Quotient.mk_surjective (I := J)
  exact ⟨_, _, _, isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.factor_surjective l), Ideal.Quotient.mkₐ O J, i, su,
    fun u => IsScal.p_mem (O := O) ((AnalyticLocalRing.loc (O := O) (B := Ser O σ)).1 _ (i.1 _ (by simpa using u))), Ideal.mk_ker, fun x _ l =>
    ⟨⟨Ideal.Quotient.liftₐ J x.f l, Ideal.Quotient.liftₐ J x.pt fun _ m => pt_zero x (l m), su.forall.2 x.res, x.fin.imp fun _ h => ⟨h.1, su.forall.2 h.2⟩⟩,
      ⟨su.forall.2 fun a u => (u.of_map x.pt a).map _⟩, rfl⟩⟩

theorem mat_toK (z : PlainUniversalRingEmpty O D n →ₐ[O] B) : ((uP O D Empty n).map (z.comp (toK O D Empty n))).mat = ((uP O D Empty n).map z).mat := by rw [LocalAtP.NearRatio.map_comp_toK]; rfl
theorem Q_map (q) (x : Tay E (PlainUniversalRingEmpty O D n) R) (f : R →ₐ[E.κ] R') : (x.map f).sol.dat.Q q = (x.sol.dat.Q q).map f := by
  rw [← xQ_eq_map_dat_Q, ← xQ_eq_map_dat_Q]; exact (map_tQ_eq q _ fun _ => rfl).symm

theorem distinguished₂ [IsLocalRing B] (q) (π : PlainUniversalRingEmpty O D n →ₐ[O] B) [IsLocalHom π] : (xQ q π).IsDistinguishedAt (maximalIdeal B) := by
  rw [xQ_eq_map_dat_Q, Summands₂.Q_dat]
  exact ⟨⟨fun {i} h => RankInduction₂.Rep.dat_mem (P := ((uP O D Empty n).map π).toSol) (fun a => Pl.uP_mem π (.inl a)) (.a q ⟨i, by simpa using h⟩)⟩, Matrix.charpoly_monic _⟩

variable {k : Kind O D} (τ : Line k S) {χ : τ.T.LevelClassGroup →* Oˣ}

theorem exists_rep [IsCNL B] (hp : (p : B) ∈ maximalIdeal B) {P : Pl D Empty n B} (s : IsPlainSolution 0 D.K.G B S P) (m : ∀ a, P.co a ∈ maximalIdeal B) :
    ∃ ρ : MatRep D.K.G (Fin (n + 1)) B, MC.Small τ.T ρ ∧ ∀ g, ρ g = k.rep P.mat g := by
  have e (g) : P.mat g = toMat P.t (P.r g) := by rw [Sol.mat, s.x]
  let ρ : MatRep D.K.G (Fin (n + 1)) B := ⟨⟨P.mat, by rw [e, Subgroup.coe_one, s.junk _ (.inr (.inl rfl)), toMat_one]⟩, fun g h => by
    simp only [e]
    rw [Subgroup.coe_mul, s.mul _ g.2 _ h.2, Pl.mul, dmul_zero_exp_eq_omul, toMat_orderMul, LocalAtP.star, if_pos (D.K.le g.2)]⟩
  have r : ρ.IsRep B S.set := ⟨hp, fun i j => by
    change IsCont B fun g => P.mat g i j
    simp only [e]; exact (IsCont.const _).mul (s.cont i j), fun g h => (e g).trans (by rw [s.unr g h, toMat_one])⟩
  replace r : ρ.IsRep B τ.T.set := r.mono (le_sup_right.trans τ.le.le : S ≤ τ.T)
  have o (g i j) : (P.mat g - 1) i j ∈ maximalIdeal B := by
    rw [e, ← toMat_one P.t, Matrix.sub_apply, toMat_apply, toMat_apply, ← mul_sub]
    exact Ideal.mul_mem_left _ _ (m (.inr (.inr (g.1, i, j))))
  by_cases d : k.dual
  · exact ⟨ρ.dual, ⟨r.dual, fun g i j => by simpa [MatRep.dual, ρ, Matrix.one_apply, eq_comm] using o g⁻¹ j i, τ.ne⟩, fun _ => (if_pos d).symm⟩
  · exact ⟨ρ, ⟨r, o, τ.ne⟩, fun _ => (if_neg d).symm⟩

section
variable (χ) (θ θ' : Meas R τ.T'.LevelClassGroup) (Q : R[X]) (P : Sol D.K n R) (α : E.Λ)
def Like : Prop := ∃ u, IsUnit u ∧ ∀ ξ : τ.T'.LevelClassGroup →ₜ* Multiplicative ℤ_[p], τ.der χ θ Q α ξ = u * τ.der χ θ' Q α ξ
structure Sure : Prop where
  simple : LocalAtP.Simple (P.dat.Q τ.q) α
  live : IsUnit (τ.der χ θ (P.dat.Q τ.q) α τ.lam)
  xi : IsUnit (τ.der χ (k.KuriharaMeasure τ.T' P.mat) (P.dat.Q τ.q) α τ.lam)
def gr : R ⊗[E.κ] E.W := if Sure τ χ θ P α then τ.ratio χ θ (P.dat.Q τ.q) α else τ.Γ χ P.mat α + 1
end

variable (χ) in
structure Good (I : Ideal (PlainUniversalRingEmpty O D n)) (u : PlainUniversalRingEmpty O D n) (θ : Meas (PlainUniversalRingEmpty O D n) τ.T'.LevelClassGroup) (z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ) (α : E.Λ) : Prop where
  sm : Line.IsSmall χ
  ge : plainSolutionIdeal O 0 D.K.G S ≤ I
  loc : IsLocalHom z
  one : z u ≠ 0
  fits : τ.Fits χ z α
  live : ∀ x : Tay E (PlainUniversalRingEmpty O D n) E.pt, x.pt = z → IsUnit (τ.der χ (vl u θ x) (x.sol.dat.Q τ.q) α τ.lam)
  bdd : ∃ (C : Ideal (PlainUniversalRingEmpty O D n)) (f : _), z f ≠ 0 ∧ (∀ r ∈ C, f * r ∈ I) ∧
    ∀ (B : Type) [CommRing B] [IsCNL B] (π : PlainUniversalRingEmpty O D n →+* B), IsLocalHom π → C ≤ RingHom.ker π → ∃ θ' : MC.𝔸 B τ.T'.LevelClassGroup, meas θ' = π ∘ θ

variable {τ} {z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ} {x : Tay E (PlainUniversalRingEmpty O D n) R}

theorem gr_congr {θ θ' : Meas R τ.T'.LevelClassGroup} {P P' : Sol D.K n R} (h : θ = θ') (e : P.mat = P'.mat) : gr τ χ θ P α = gr τ χ θ' P' α := by
  have q : P.dat.Q τ.q = P'.dat.Q τ.q := by rw [Summands₂.Q_dat, Summands₂.Q_dat, e]
  have i (P : Sol D.K n R) : Sure τ χ θ' P α ↔ _ ∧ _ ∧ _ := ⟨fun s => ⟨s.1, s.2, s.3⟩, fun s => ⟨s.1, s.2.1, s.2.2⟩⟩
  subst h
  exact if_congr (by rw [i, i, q, e]) (by rw [q]) (by rw [e])

theorem fits_toK (f : τ.Fits χ z α) : τ.Fits χ (z.comp (toK O D Empty n)) α := by
  refine ⟨show (xQ τ.q _).IsRoot _ by rw [xQ_comp_toK]; exact f.1, ?_⟩
  intro M
  rw [show M = _ from mat_toK ((Algebra.algHom O E.Λ E.pt).comp z)]
  exact f.2

theorem simple (l : IsLocalHom x.pt) (f : τ.Fits χ x.pt α) : LocalAtP.Simple (x.sol.dat.Q τ.q) α := by
  have k (M : Mat n E.pt) (s : M.charpoly.Separable) : (M - 1).charpoly.Separable := by
    rw [← map_one (Matrix.scalar _), Matrix.charpoly_sub_scalar]
    simpa [Polynomial.Separable, Polynomial.derivative_comp] using IsCoprime.map s (Polynomial.compRingHom (.X + 1))
  have : ((xQ τ.q x.pt).map (algebraMap _ E.pt)).Separable := by
    rw [map_tQ_eq τ.q (f' := ((Algebra.algHom O E.Λ E.pt).comp x.pt).comp (plainDataHom O D n)) _ fun _ => rfl, ← xQ, xQ_eq_map_dat_Q, Summands₂.Q_dat]
    exact k _ f.out.1
  rw [← xQ_eq_map_dat_Q]
  exact LocalAtP.NearRatio.simple x (LocalAtP.NearRatio.small_root τ.q (LocalAtP.NearRatio.loc_comp l _) f.1) f.1 fun r d => this.eval₂_derivative_ne_zero (.id _) r.map
    (by rw [Polynomial.derivative_map]; exact Polynomial.IsRoot.map d)

theorem like_smul (sm : Line.IsSmall χ) {θ : Meas R τ.T'.LevelClassGroup} (h : IsMeas θ) {Q} (s : LocalAtP.Simple Q α) {c : R} (u : IsUnit c) : Like τ χ (c • θ) θ Q α := by
  refine ⟨algebraMap R _ c, u.map _, fun ξ => ?_⟩
  have a := ((IsCont.padic (A := E.Λ) (by simpa using map_nonunit (algebraMap O E.Λ) _ (IsScal.p_mem (p := p))) ((algebraMap O E.Λ).comp (padicIntHom p O))
    (continuous_toAdd.comp ξ.continuous)).algebraMap R).mul ((τ.twist_eq_iff sm s _).1 rfl).1
  have := h.add_integ h (F := fun g => padicIntHom p O (ξ g).toAdd • τ.twist χ Q α g) (by simp only [Algebra.smul_def]; exact a) (c - 1)
  rw [sub_smul, sub_smul, one_smul, one_smul, sub_add_cancel, sub_add_cancel] at this
  exact this.trans (Algebra.smul_def ..)

namespace Good
variable {I : Ideal (PlainUniversalRingEmpty O D n)} {u : PlainUniversalRingEmpty O D n} {θ : Meas (PlainUniversalRingEmpty O D n) τ.T'.LevelClassGroup} (g : Good τ χ I u θ z α) (e : x.pt = z) {x' : Tay E' (PlainUniversalRingEmpty O D n) R₁}
include g e

theorem model (l : I ≤ x'.ker) (le : x'.ker ≤ x.ker) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (_ : PComplete p B) (π : PlainUniversalRingEmpty O D n →ₐ[O] B) (θ₁ θ₂ : MC.𝔸 B τ.T'.LevelClassGroup), IsLocalHom π ∧ Function.Surjective π ∧
      (∀ {E : LocalAtP.Scal O} {R} (x : Tay E _ R), IsLocalHom x.pt → x'.ker ≤ x.ker → ∃ y : Tay E B R, IsLocalHom y.pt ∧ y.comp π = x) ∧
      ∀ {E : LocalAtP.Scal O} {R} (y : Tay E B R) {x α}, IsLocalHom y.pt → y.comp π = x → IsUnit (x.f u) → LocalAtP.Simple (x.sol.dat.Q τ.q) α → IsMeas (vl u θ x) ∧
        Like τ χ (vl u θ x) (y.f ∘ meas θ₁) (x.sol.dat.Q τ.q) α ∧ Like τ χ (k.KuriharaMeasure τ.T' x.sol.mat) (y.f ∘ meas θ₂) (x.sol.dat.Q τ.q) α := by
  subst e
  obtain ⟨B, _, _, _, π, loc, su, hp, ker, fac⟩ := factor RealPair.std_zero_K_G.isCNL_quotient_plainSolutionIdeal₂ (g.ge.trans l) (RingHom.ker_ne_top x'.f)
  have pc : PComplete p B := .of_mem _ hp
  obtain ⟨C, f, ne, cut, bd⟩ := g.bdd
  obtain ⟨θ₁, h₁⟩ := bd B π.toRingHom ⟨loc.1⟩ fun r m => ker.ge (kill x' (unit_of_le le ne) (l (cut r m)))
  obtain ⟨ρ, small, hρ⟩ := exists_rep τ hp ((RealPair.std_zero_K_G.plainSolutionIdeal_le π).1 ((g.ge.trans l).trans ker.ge)) (Pl.uP_mem π)
  refine ⟨B, _, _, ‹_›, pc, π, θ₁, MC.Xi D.B k.t ((algebraMap O B).comp k.j) ρ τ.T', loc, su, fac, ?_⟩
  rintro E R y _ α _ rfl un s
  rw [show vl u θ (y.comp π) = Ring.inverse ((y.comp π).f u) • (y.f ∘ meas θ₁) by rw [h₁]; exact funext fun _ => mul_comm ..]
  refine ⟨Submodule.smul_mem _ _ (y.isMeas θ₁), like_smul g.sm (y.isMeas θ₁) s un.ringInverse, ?_⟩
  rw [Summands₂.Q_dat] at s ⊢
  refine (τ.der_Xi g.sm y small (x := (y.comp π).sol.mat) (fun a => ?_) s).2
  have m (a) : (((uP O D Empty n).map π).mat a).map y.f = (y.comp π).sol.mat a := map_toMat _ y.f.toRingHom _
  rw [hρ, Kind.rep, Kind.rep, ← m, ← m]
  split_ifs <;> rfl

theorem sure (l : I ≤ x.ker) : Sure τ χ (vl u θ x) x.sol.toSol α ∧ IsMeas (vl u θ x) := by
  obtain ⟨B, _, _, _, _, π, θ₁, θ₂, -, -, fac, H⟩ := g.model e l le_rfl
  subst e
  obtain ⟨y, loc, e⟩ := fac x g.loc le_rfl
  have s := simple g.loc g.fits
  obtain ⟨m, -, c, un, h⟩ := H y loc e ((unit_iff x).2 g.one) s
  obtain ⟨-, -, c', -, h'⟩ := H (LocalAtP.NearRatio.res y) (x := LocalAtP.NearRatio.res x) loc (by rw [← e]; rfl) ((unit_iff _).2 g.one) (simple (x := LocalAtP.NearRatio.res x) g.loc g.fits)
  refine ⟨⟨s, (τ.ratio_map g.sm s m (R' := E.pt) R.r).2.1 ?_, ?_⟩, m⟩
  · rw [← vl_map_eq_comp (R' := E.pt) θ g.one, ← Q_map (R' := E.pt)]; exact g.live _ rfl
  rw [h]
  refine un.mul ((τ.ratio_map g.sm s (y.isMeas θ₂) (R' := E.pt) R.r).2.1 ?_)
  rw [← Q_map (R' := E.pt)]
  refine isUnit_of_mul_isUnit_right (x := c') ((congrArg IsUnit (h' τ.lam)).mp ?_)
  rw [Summands₂.Q_dat, show (LocalAtP.NearRatio.res x).sol = _ from Lo.sol_r x]
  exact g.fits.2.2

theorem gr_eq (l : I ≤ x.ker) : gr τ χ (vl u θ x) x.sol.toSol α = τ.ratio χ (vl u θ x) (x.sol.dat.Q τ.q) α := if_pos (g.sure e l).1
theorem has (l : I ≤ x.ker) {θ'} (h : ∀ c, θ' c = vl u θ x c) : τ.Has χ x α θ' (gr τ χ (vl u θ x) x.sol.toSol α) := by
  obtain rfl := funext h
  exact ⟨(g.sure e l).1.2, (g.gr_eq e l).symm⟩
theorem gr_map (l : I ≤ x.ker) (f : R →ₐ[E.κ] R') :
    gr τ χ (vl u θ (x.map f)) (x.map f).sol.toSol α = f.toLinearMap.rTensor _ (gr τ χ (vl u θ x) x.sol.toSol α) := by
  rw [g.gr_eq e l, g.gr_eq (x := x.map f) e (l.trans (RealPair.ker_map x f)), vl_map_eq_comp θ (e ▸ g.one), Q_map]
  exact (τ.ratio_map g.sm (g.sure e l).1.1 (g.sure e l).2 f).1

theorem closed (l : I ≤ x'.ker) (le : x'.ker ≤ x.ker) (loc : IsLocalHom x'.pt) (sp : (xQ τ.q x'.pt).Splits)
    (ag : ∀ α, (xQ τ.q x'.pt).IsRoot (α - 1) → gr τ χ (vl u θ x') x'.sol.toSol α = τ.Γ χ x'.sol.mat α) :
    gr τ χ (vl u θ x) x.sol.toSol α = τ.Γ χ x.sol.mat α := by
  obtain ⟨B, _, _, _, _, π, θ₁, θ₂, _, su, fac, H⟩ := g.model e l le
  have s := (g.sure e (l.trans le)).1
  subst e
  obtain ⟨y, i, e⟩ := fac x g.loc le
  obtain ⟨y', i', e'⟩ := fac x' loc le_rfl
  have key {E : LocalAtP.Scal O} {R} (y : Tay E B R) {x α} (i : IsLocalHom y.pt) (e : y.comp π = x) (un : IsUnit (x.f u)) (s : Sure τ χ (vl u θ x) x.sol.toSol α)
      (Q) (q : Q = (xQ τ.q π).map y.f.toRingHom) : LocalAtP.Simple Q α ∧ (gr τ χ (vl u θ x) x.sol.toSol α = τ.Γ χ x.sol.mat α ↔
        τ.der χ (y.f ∘ meas θ₁) Q α τ.ξ * τ.der χ (y.f ∘ meas θ₂) Q α τ.lam = τ.der χ (y.f ∘ meas θ₂) Q α τ.ξ * τ.der χ (y.f ∘ meas θ₁) Q α τ.lam) := by
    obtain rfl : Q = x.sol.dat.Q τ.q := by rw [q, ← xQ_eq_map_dat_Q, ← e]; exact map_tQ_eq _ _ fun _ => rfl
    obtain ⟨-, ⟨c, -, h⟩, c', -, h'⟩ := H y i e un s.1
    refine ⟨s.1, ?_⟩
    rw [gr, if_pos s, Line.Γ, ← Summands₂.Q_dat]
    simp only [Line.ratio, h, h']
    exact minor_iff (h _ ▸ s.2) (h' _ ▸ s.3)
  have a := key y i e ((unit_iff x).2 g.one) s _ rfl
  have q : (xQ τ.q π).map y'.pt.toRingHom = xQ τ.q x'.pt := by rw [← e']; exact map_tQ_eq _ _ fun _ => rfl
  refine a.2.2 (τ.minor_eq g.sm y' y ?_ (distinguished₂ τ.q π) (q ▸ sp) θ₁ θ₂ a.1 fun α' r => ?_)
  · subst e e'
    exact su.forall.2 fun _ m => le m
  have h := ag α' (q ▸ r)
  refine (key y' i' e' (unit_of_le le g.one) (of_not_not fun no => ?_) _ rfl).imp_right (·.1 h)
  have := LocalAtP.Scal.isDomain_W (E := E')
  rw [gr, if_neg no] at h
  exact one_ne_zero (add_eq_left.1 h)
end Good

end ArtinAllFields.EF.Rat.JetComparison
