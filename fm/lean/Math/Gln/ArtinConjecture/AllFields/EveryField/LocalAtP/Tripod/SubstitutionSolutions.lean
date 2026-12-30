import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.ExponentAlgebra
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n k : ℕ} {S : D.K.Lev}
  {J : Type} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)} {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)} {π : Equiv.Perm (Fin (n + 1))} {E : Scal O}
variable {R R' Λ : Type} [CommRing R] [CommRing R'] [CommRing Λ] [Algebra Λ R] {P : Pl D J n R} {c m : ℕ} {I : Ideal R}

namespace FigureSolutions
theorem parameters_map (f : R → R') : parameters₂ (P.map f) = f ∘ parameters₂ P := by ext (_ | _) <;> rfl
theorem parameters_mem_of_co_mem (m : ∀ a, P.co a ∈ I) : ∀ q, parameters₂ P q ∈ I := Sum.rec (fun j => m (.inl (.loc (.t j)))) fun a => m (.inr (.inl a))
theorem mat_mem (ok : d.Ok) (inj : Injective e) {τ} (y : Mat n R) (h : ∀ i j, (y - 1) i j ∈ I) (i j) : (figureMatrix d Q e τ y - 1) i j ∈ I := by
  rw [figureMatrix_sub ok inj]; exact I.mul_mem_left _ (h _ _)
theorem dat_mem (ok : d.Ok) (inj : Injective e) (m : ∀ a, P.co a ∈ I) : ∀ a, (dat d e P).co a ∈ I := by
  rintro ((_ | ⟨v, g, i⟩) | ⟨v, i⟩ | ⟨v, i⟩)
  · exact m (.inl (.loc (.par .w)))
  · exact m (.inl (.loc (.par (.δ v g (e i)))))
  · have this (i) : Ideal.Quotient.mk I (P.η v i) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (m (.inl (.η v i)))
    simp only [Dat.co, dat]
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map, Polynomial.map_modByMonic _ (Matrix.charpoly_monic _), Summands₂.map_poly]
    simp [poly, this]
  · exact Ideal.pow_le_self (by rw [Fintype.card_fin]; omega)
      (Matrix.coeff_charpoly_mem_ideal_pow (mat_mem ok inj (P.x (frob v.1)).y fun i j => m (.inl (.x _ (.y i j)))) i.1)

theorem comp_ext {σ : Type} [Algebra O R] (f : Ser O σ →ₐ[O] R) {g g' : PlainUniversalRing O D J n →ₐ[O] Ser O σ}
    (h : ((uP O D J n).map g).map f.toRingHom = ((uP O D J n).map g').map f.toRingHom) : f.comp g = f.comp g' :=
  AlgHom.ext fun r => (RingHom.sub_mem_ker_iff f).1 (Ser.sub_mem g g' (fun i => (RingHom.sub_mem_ker_iff f).2 <| by
    have := Pl.co_inj.1 h i
    simp only [Pl.co_map, uP, Pl.co_of] at this; exact this) r)
theorem map_comp {B : Type} [CommRing B] [Algebra O B] [Algebra O R] [Algebra O R'] (f : R →ₐ[O] R') (g : R' →ₐ[O] B) :
    P.map (g.comp f) = (P.map f).map g.toRingHom := rfl
theorem uP_map_toK : (uP O D J n).map (toK O D J n) = (uP O D J n).toK :=
  Pl.map_hom (Pl.plain_mem (fun a => Pl.uP_mem' (.inl a)) fun _ => Ser.X_mem _)
theorem uP_map_comp_toK [Algebra O R] (f : PlainUniversalRing O D J n →ₐ[O] R) : (uP O D J n).map (f.comp (toK O D J n)) = ((uP O D J n).map f).toK := by
  rw [map_comp, uP_map_toK]; exact Pl.plain_map ..
theorem uP_map_subP (le : c + m ≤ k) : (uP O D Empty m).map (subSolutionHom O D k c m) = (uP O D Empty k).sub c m := Pl.map_hom (Pl.sub_mem Pl.uP_mem' le)
theorem uT_map_comp_dataP [Algebra O R] (f : PlainUniversalRingEmpty O D k →ₐ[O] R) : (uT O D.K k).map (f.comp (plainDataHom O D k)) = ((uP O D Empty k).map f).dat :=
  (congrArg (Dat.map f.toRingHom) (Dat.map_hom (O := O) (Rep.dat_mem (P := (uP O D Empty k).toSol) fun a => Pl.uP_mem' (.inl a)))).trans (Sol.dat_map _ _).symm
end FigureSolutions

theorem dat_map (f : R →+* R') : (dat d e P).map f = dat d e (P.map f) := by
  have this (g) : (figureMatrix d ∅ e (parameters₂ (P.map f)) ((P.map f).x g).y - 1).charpoly = (figureMatrix d ∅ e (parameters₂ P) (P.x g).y - 1).charpoly.map f := by
    rw [← Matrix.charpoly_map, Matrix.map_sub _ (map_sub f), map_figureMatrix, Matrix.map_one _ f.map_zero f.map_one, FigureSolutions.parameters_map]; rfl
  refine Dat.ext rfl rfl (funext₂ fun v i => ?_) (funext₂ fun v i => ?_) <;> simp only [dat, Dat.map, comp_apply, this, ← Polynomial.coeff_map]
  rw [Polynomial.map_modByMonic _ (Matrix.charpoly_monic _), Summands₂.map_poly]; rfl
theorem figure_map (f : R →+* R') : (figureAux d Q e P).map f = figureAux d Q e (P.map f) := by
  rw [figureAux, figureAux, Pl.push_map f (map_figureMatrix f), Subsingleton.elim (f ∘ Empty.elim) Empty.elim, map_figureParam, ← dat_map, FigureSolutions.parameters_map]; rfl
theorem uT_map_comp_hk [Algebra O R] (ok : d.Ok) (inj : Injective e) (f : PlainUniversalRing O D J n →ₐ[O] R) :
    (uT O D.K k).map (f.comp (hk O D d e)) = dat d e ((uP O D J n).map f) :=
  (congrArg (Dat.map f.toRingHom) (Dat.map_hom (O := O) (FigureSolutions.dat_mem ok inj Pl.uP_mem'))).trans (dat_map _)

namespace IsPre
variable (h : IsPre d Q e)
include h
theorem co_mem (m : ∀ a, P.co a ∈ I) : ∀ a, (figureAux d Q e P).co a ∈ I :=
  Pl.push_mem m (FigureSolutions.mat_mem h.ok h.inj) (fun j => let ⟨q, a, b⟩ := h.pos j; I.mem_of_dvd (dvd_figureParam a b) (FigureSolutions.parameters_mem_of_co_mem m q)) nofun
    fun v i => FigureSolutions.dat_mem h.ok h.inj m (.η v i)
theorem map_figureAlgHom : (uP O D Empty k).map (figureAlgHom O D d Q e) = figureAux d Q e (uP O D J n) := Pl.map_hom (h.co_mem Pl.uP_mem')
end IsPre

namespace IsFigure
variable (h : IsFigure d Q Z e)
include h
theorem isPlainSolution_figure (s : IsPlainSolution d H Λ S P) (u : P.Units d) (z : ∀ q ∈ Z, parameters₂ P q = 0) (sy : H = D.K.G ∨ H = D.F ∧ Symm d Q) : IsPlainSolution 0 H Λ S (figureAux d Q e P) := by
  refine s.push h.ok isAssociativeExponents_zero u (figureLinearMap d Q e (parameters₂ P)) e h.one (by rw [dmul_zero_exp_eq_omul]; exact h.mul z) (fun g a b y => ?_) (fun v => ?_) fun v e => ?_
  · ext i j
    refine congrArg (fun a : R => a * y (e j) (e i)) (Finset.prod_congr rfl fun q m => congrArg _ ?_)
    exact (sy.resolve_left fun e => b (D.K.le (e.le a))).2 q (by simpa using m) _ _
  · have pow (y i) : figureMatrix d Q e (parameters₂ P) ((P.mul d y)^[i] 1) = opow (figureParam d Q e (parameters₂ P)) (figureMatrix d Q e (parameters₂ P) y) i := by
      rw [← iterate_omul_one_eq_opow]
      induction i with
      | zero => exact h.one
      | succ i ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih]; exact h.mul z _ _
    simp only [s.chart, map_add, map_sum, map_smul]
    simp only [figureLinearMap_apply, pow, h.one, dmul_zero_exp_eq_omul, iterate_omul_one_eq_opow, ← figureMatrix_sub h.ok h.inj]
    have ev {m} (t : Fin k → R) (η : Fin (m + 1) → R) (y) : ∑ i, η i • opow t y i = Summands₂.orderPolyEval t y (poly η) := by
      simp [Summands₂.orderPolyEval, poly, opow, ← Algebra.smul_def]
    rw [ev, ev]
    simp only [dat, s.x, figureMatrix_sub h.ok h.inj]
    rw [(Summands₂.mon_charpoly _).poly_mod, ← h.charpoly_eq, Summands₂.orderPolyEval, Summands₂.orderPolyEval, Polynomial.aeval_modByMonic_eq_self_of_root (Ot.aeval_charpoly ..)]
  · ext; simp [dat, e, poly]

theorem map_figureAlgHom : (uP O D Empty k).map (figureAlgHom O D d Q e) = figureAux d Q e (uP O D J n) := h.pre.map_figureAlgHom
theorem map_eq [Algebra O R] (f : PlainUniversalRing O D J n →ₐ[O] R) : (uP O D Empty k).map (f.comp (figureAlgHom O D d Q e)) = figureAux d Q e ((uP O D J n).map f) := by
  rw [FigureSolutions.map_comp, h.map_figureAlgHom, figure_map]; rfl

theorem plainSolutionIdeal_le {I} (l : plainSolutionIdeal O d H S ≤ I) (z : ∀ q ∈ Z, parameters₂ (uP O D J n) q ∈ I) (sy : H = D.K.G ∨ H = D.F ∧ Symm d Q) :
    plainSolutionIdeal O 0 H S ≤ I.comap (figureAlgHom O D d Q e) := by
  obtain rfl | ne := eq_or_ne I ⊤
  · exact le_top
  have st : Std D d H := ⟨h.ok, sy.imp id And.left⟩
  obtain ⟨B, _, _, _, f, loc, rfl⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (f : PlainUniversalRing O D J n →ₐ[O] B), IsLocalHom f ∧ RingHom.ker f = I :=
    have := Fact.mk ne; have := Ideal.Quotient.nontrivial_iff.2 ne; have := st.isCNL_quotient_plainSolutionIdeal₂ (O := O) (S := S)
    ⟨_, _, _, isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.factor_surjective l), Ideal.Quotient.mkₐ O I, RankInduction₂.Rep.localMkₐ, Ideal.mk_ker⟩
  refine isAssociativeExponents_zero.plainSolutionIdeal_le_comap (h.pre.co_mem Pl.uP_mem') f ?_
  rw [figure_map]
  exact h.isPlainSolution_figure ((st.plainSolutionIdeal_le f).1 l) (h.ok.units (Pl.uP_mem f)) (by rw [FigureSolutions.parameters_map]; exact z) sy

theorem fl_le_comap_figureAlgHom (mono : StrictMono (π.symm ∘ e)) : fl O S 0 ∅ 1 ≤ (fl O S d Z π).comap (figureAlgHom O D d Q e) := by
  obtain ⟨B, _, _, f, k⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (f : PlainUniversalRing O D J n →ₐ[O] B), RingHom.ker f = fl O S d Z π :=
    ⟨_, _, _, Ideal.Quotient.mkₐ O _, Ideal.mk_ker⟩
  obtain ⟨a, b, c⟩ := (fl_le_ker_iff f).1 k.ge
  rw [← k]
  refine (fl_le_ker_iff (f.comp (figureAlgHom O D d Q e))).2 ⟨h.plainSolutionIdeal_le a b (.inl rfl), nofun, ?_⟩
  rw [h.map_eq]
  generalize (uP O D J n).map f = P at c
  refine ⟨c.w, fun v g i j o => mul_eq_zero_of_right _ ?_, fun v g i => (figureMatrix_apply ..).trans ?_⟩
  · simpa using c.tri v g ((π.symm ∘ e) i) ((π.symm ∘ e) j) (by simpa only [Out, mono.lt_iff_lt] using o)
  · rw [mon_self h.ok, one_mul]; exact c.chr ..

theorem figureAlgHom_comp_toK : (figureAlgHom O D d Q e).comp (toK O D Empty k) = (toK O D J n).comp (figureAlgHom O D d Q e) := by
  refine (Pl.hom_map _).symm.trans (.trans (congrArg _ ?_) (Pl.hom_map _))
  rw [h.map_eq, FigureSolutions.uP_map_comp_toK, h.map_figureAlgHom, FigureSolutions.uP_map_toK]
  generalize uP O D J n = P
  refine congrArg (Pl.mk _ _) (funext fun g => ?_)
  show dite _ _ _ = figureMatrix d Q e (parameters₂ P) (dite _ _ _)
  split_ifs; exacts [rfl, h.one.symm]

theorem figure_dat : (figureAux d Q e P).dat = dat d e P :=
  Dat.ext rfl rfl rfl (funext₂ fun v i => congrArg (Polynomial.coeff · i.1) (h.pre.charpoly_sub (P.x (frob v.1)).y))
theorem comp_data : (figureAlgHom O D d Q e).comp (plainDataHom O D k) = hk O D d e := by
  rw [← Dat.hom_map (AlgHom.comp ..), FigureSolutions.uT_map_comp_dataP, h.map_figureAlgHom, h.figure_dat, hk]

theorem figure_summand_map (f : R →+* R') (le : c + m ≤ k) (z : Summands₂.Ends c m (figureParam d Q e (parameters₂ (P.map f)))) :
    ((figureAux d Q e P).sub c m).map f = figureAux d Q (e ∘ sh c) (P.map f) := by
  have t {R : Type} [CommRing R] (τ : _ → R) : blockParameter₂ c m (figureParam d Q e τ) = figureParam d Q (e ∘ sh c) τ := by
    ext j; simp only [Summands₂.blockParameter_eq le, figureParam, comp_apply, sh_castSucc le, sh_succ le]
  have el (t : Fin k → R) (y) : submatrixElement c m t ⟨figureMatrix d Q e (parameters₂ P) y, 0⟩ = ⟨figureMatrix d Q (e ∘ sh c) (parameters₂ P) y, 0⟩ :=
    El.ext rfl (funext fun j => by simp [Summands₂.submatrixElement_e, Summands₂.blockParameter_eq le])
  have cp {R : Type} [CommRing R] (τ : _ → R) (y) : (toMat (blockParameter₂ c m (figureParam d Q e τ)) (Summands₂.sm c m (figureMatrix d Q e τ y)) - 1).charpoly =
      (figureMatrix d ∅ (e ∘ sh (k := m) c) τ y - 1).charpoly := by rw [t]; exact (h.pre.sub le).charpoly_sub y
  have mp {k} (e : Fin (k + 1) → _) (y) : (figureMatrix d ∅ e (parameters₂ P) y - 1).charpoly.map f = (figureMatrix d ∅ e (parameters₂ (P.map f)) (y.map f) - 1).charpoly := by
    rw [← Matrix.charpoly_map, Matrix.map_sub _ (map_sub f), map_figureMatrix, Matrix.map_one _ f.map_zero f.map_one, FigureSolutions.parameters_map]
  rw [← figure_map]
  refine Pl.ext rfl rfl (congrArg (f ∘ ·) (t _)) (funext₂ fun _ _ => congrArg (El.map f) (el ..)) (funext fun _ => congrArg (El.map f) (el ..))
    (funext₂ fun v i => ?_) (funext fun _ => congrArg (El.map f) (el ..)) rfl rfl
  show f ((poly ((dat d e P).η v) %ₘ (toMat (blockParameter₂ c m (figureParam d Q e (parameters₂ P))) (Summands₂.sm c m (figureMatrix d Q e (parameters₂ P) (P.x (frob v.1)).y)) - 1).charpoly).coeff i) =
    f ((dat d (e ∘ sh c) P).η v i)
  have dv := z.dvd le (figureMatrix d Q e (parameters₂ (P.map f)) ((P.x (frob v.1)).y.map f))
  rw [cp, h.pre.charpoly_sub] at dv
  simp only [dat, cp]
  rw [(Summands₂.mon_charpoly _).poly_mod]
  simp only [← Polynomial.coeff_map, Polynomial.map_modByMonic _ (Matrix.charpoly_monic _), mp]
  rw [Polynomial.modByMonic_eq_of_dvd_sub (Matrix.charpoly_monic _) (dv.trans (Polynomial.dvd_modByMonic_sub ..))]

theorem figure_summand (le : c + m ≤ k) (z : Summands₂.Ends c m (figureParam d Q e (parameters₂ P))) : (figureAux d Q e P).sub c m = figureAux d Q (e ∘ sh c) P :=
  h.figure_summand_map (P := P) (.id R) le z
theorem comp_sub [Algebra O R] (f : PlainUniversalRing O D J n →ₐ[O] R) (le : c + m ≤ k) (z : Summands₂.Ends c m (figureParam d Q e (parameters₂ ((uP O D J n).map f)))) :
    (f.comp (figureAlgHom O D d Q e)).comp (subSolutionHom O D k c m) = f.comp (figureAlgHom O D d Q (e ∘ sh c)) := by
  rw [AlgHom.comp_assoc]; refine FigureSolutions.comp_ext f ?_
  rw [FigureSolutions.map_comp, FigureSolutions.uP_map_subP le, Pl.sub_map _ ⟨(Ser.isLocalHom_ser (figureAlgHom O D d Q e)).1⟩, (h.pre.sub le).map_figureAlgHom, figure_map,
    ← h.figure_summand_map f.toRingHom le z, ← h.map_figureAlgHom]; rfl
end IsFigure

end ArtinAllFields.EF.LocalAtP.TripodSolutions
