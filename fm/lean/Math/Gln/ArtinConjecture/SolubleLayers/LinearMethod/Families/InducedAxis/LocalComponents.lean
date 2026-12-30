import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.LimitForms
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Axis
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Weights
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.BaseChange
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Weil
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.NormsInCompletionTowers
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.TensorDualSum

noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam.Tr
open Filter Polynomial NumberField Main.LayerFamilies
open ArtinGalois.Fam (SatAt UnrAt Datum Arith)
open LocalCorrespondence (WD)
variable {J : ArtinGalois.Fam.Base} {k : DworkFamily.St.Fld} [NumberField k] {n e : ℕ} {φ : RamanujanSelberg.G k n → ℂ} {π π' : Z.Form}

def Exp {x} (V : WD x n) (e : ℕ) : Prop := ∀ w, LocalCorrespondence.LF.deg w = 0 → V.ρ w ^ e = 1

theorem Exp.iso {x} {V U : WD x n} (h : Exp V e) (i : V.Iso U) : Exp U e := fun w d => by
  obtain ⟨X, -, c⟩ := i
  exact X.isUnit.mul_eq_right.1 (by rw [← (SemiconjBy.pow_right (c w).symm e).eq, h w d, mul_one])

theorem Exp.dual {x} {V U : WD x n} (h : Exp U e) (i : V.IsDual U) : Exp V e := fun w d => by
  obtain ⟨X, -, c⟩ := i
  have : ∀ m : ℕ, (V.ρ w).transpose ^ m * X * U.ρ w ^ m = X := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ']; nth_rw 1 [← c w] at ih; simpa only [mul_assoc] using ih
  rw [← Matrix.transpose_eq_one, Matrix.transpose_pow]
  exact X.isUnit.mul_eq_right.1 (by simpa only [h w d, mul_one] using this e)

theorem exp_unr {x} {V : WD x n} (h : V.Unr) (w) (d : LocalCorrespondence.LF.deg w = 0) : V.ρ w = 1 :=
  Matrix.ext_iff_mulVec.2 fun y => ((Z.Form.FC.mem_inv (y := y)).1 (h.2.ge trivial) w d).trans (Matrix.one_mulVec y).symm

def HasParameterExponent (w : RamanujanSelberg.Pl k) (φ : RamanujanSelberg.G k n → ℂ) (e : ℕ) : Prop := ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → Exp V e

theorem exp_ord {D : Datum J} {lam v χ w φ} (ov : ArtinGalois.Fam.PlaceLiesAbove w v) (h : ArtinGalois.Fam.Ord (D := D) lam v χ w φ) (pw : ∀ x, (χ x).1 ^ e = 1) :
    HasParameterExponent w φ e := fun a ε r L V par => by
  suffices ∀ V', (D.AbP w → V' = V) → (¬ D.AbP w → V.IsDual V') → Exp V' e by
    by_cases c : D.AbP w
    · exact this V (fun _ => rfl) (absurd c)
    · exact (ArtinGaloisProofs.LocalParameterResInd.dual_ex V).elim fun U d => (this U (absurd · c) fun _ => d).dual d
  intro V' h1 h2
  obtain ⟨U, s, unr, last, -⟩ := h a ε r L V V' par h1 h2
  obtain ⟨V₁, iso, -, dg⟩ := Z.Weil.exists_diagonal s
  refine Exp.iso (fun u d => ?_) (Z.Form.FC.iso_symm iso)
  rw [dg, Matrix.diagonal_pow, Matrix.diagonal_eq_one]
  ext i
  obtain ne | rfl := ne_or_eq i (ArtinGalois.Fam.lastIndex₂ D)
  · simp [exp_unr (unr i ne) u d]
  obtain ⟨x, hx⟩ : ∃ x : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w), x.Over := by
    obtain ⟨P, -, e1, e2⟩ := ov
    rw [← show w.under (𝓞 D.F) = v from IsDedekindDomain.HeightOneSpectrum.ext ((congrArg (Ideal.under (𝓞 D.F)) e1).symm.trans e2)]
    exact WeilDeligneDictionary.WeilDeligneExtensionRestriction.ex_ext w
  have one := (ArtinGaloisProofs.F8R_T.norm_iff v _).1 (ArtinGaloisProofs.DegreeOneTowerBaseChange.norm_extension_norm_eq_one x (((L.1 _).2.1 u).trans (by rw [d, zpow_zero])))
  obtain ⟨y, ey⟩ := (Valuation.valuationSubring.integers (Valued.v (R := v.adicCompletion D.F))).isUnit_of_one' (x := ⟨_, one.le⟩) one
  rw [Pi.pow_apply, last x hx y (a _ u) (congrArg Subtype.val ey).symm u rfl, ← map_pow, pw y, map_one]; rfl

variable (π φ) in
def Like : Prop := ∃ ψ : RamanujanSelberg.G k n → ℂ, π.IsUnitaryFormOf ψ ∧ ∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u ψ a ↔ RamanujanSelberg.Sat u φ a

theorem Like.toral (h : Like φ π) (sp : ArtinGalois.Aut.Sph φ) {v} (t : ArtinGalois.Fam.Toral (pl k v) φ) (x : HasParameterExponent (pl k v) φ e) : ToralAt π v e := by
  obtain ⟨V, a, ε, r, σ, L, loc, iso⟩ := π.exists_isPar (π.pl v)
  obtain ⟨ψ, ⟨_, _, _, _, _, _, rfl⟩, h⟩ := h
  have par : ArtinGalois.Aut.HasFiniteLocalParameter r (pl k v) φ V := ⟨σ, ⟨sp, loc.imp fun T z => ⟨z.1, z.2.1, fun y n =>
    (z.2.2 y n).imp_right fun s => (s.and h).mono fun _ s a t => s.1 a ((s.2 a).2 t)⟩⟩, iso⟩
  obtain ⟨U, s⟩ := t a ε r L V par
  obtain ⟨V', i, N, dg⟩ := Z.Weil.exists_diagonal s
  exact ⟨V', ⟨a, ε, r, σ, L, loc, Z.Form.FC.iso_trans iso i⟩, N, fun u => (congrArg Matrix.IsDiag (dg u)).mpr (Matrix.isDiag_diagonal _), (x a ε r L V par).iso i⟩

theorem cont_of_fin {η : Multiplicative (Fin n → ℤ_[J.p]) →* (PadicHodge.Qp J.p)ˣ} (h : IsOfFinOrder η) : Continuous η := by
  obtain ⟨N, N0, e⟩ := h.exists_pow_eq_one
  have : ∀ᶠ a : ℤ_[J.p] in nhds 0, ↑N ∣ a := (tendsto_norm_zero.eventually_lt_const (u := ‖(N : ℤ_[J.p])‖) (by simp [N0.ne'])).mono fun a h =>
    (ValuationRing.dvd_total _ a).resolve_right fun ⟨b, e⟩ => h.not_ge (by rw [e, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) b.2)
  refine continuous_of_continuousAt_one _ (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [eventually_all.2 fun i : Fin n => (((continuous_apply i).comp (continuous_toAdd (X := Fin n → ℤ_[J.p]))).tendsto 1).eventually this] with g h
  choose b h using h
  rw [show g = .ofAdd b ^ N from Multiplicative.toAdd.injective (funext (by simpa using h)), map_pow, map_one]
  exact DFunLike.congr_fun e _

variable (hM : AuxiliaryFamilyStatements)
include hM

theorem euler_satAt (h : π.IsUnitaryFormOf φ) :
    π.G = k.fixingSubgroup ∧ ArtinGalois.Aut.Sph φ ∧ ∀ v a, SatAt (pl k v) φ a → π.euler (π.pl v) = Z.ofRoots a := by
  have ev := @Z.Form.IsPar.eval_euler π
  have ex := π.exists_isPar
  obtain ⟨pos, cu, odd, sp, wt, inf, rfl⟩ := h
  refine ⟨rfl, sp, fun v a ha => Polynomial.funext fun t => ?_⟩
  obtain ⟨V, hV⟩ := ex (pl k v)
  obtain ⟨Φ, hΦ⟩ := Z.Form.FC.exists_frob (LocalCorrespondence.lf (pl k v))
  refine (ev hV hΦ t).trans ?_
  obtain ⟨ar, ε, r, σ, L, loc, iso⟩ := hV
  obtain ⟨u, e⟩ := (((hM.ins.smo k n φ pos ⟨cu, sp⟩).1 ar ε r L _).2.2 V a ⟨σ, ⟨sp, loc⟩, iso⟩).1 ha
  have top : V.inertiaInvariantsKerMonodromy = ⊤ := eq_top_iff.2 fun y _ => Z.Form.FC.mem_inertiaInvariants_ker_monodromy₂.2 ⟨Z.Form.FC.mem_inv.1 (u.2 ▸ trivial), by simp [u.1]⟩
  have k : (V.ρ Φ ^ 1).charpolyRev = Z.ofRoots ((V.ρ Φ).charpoly.roots.map (· ^ 1)) := Polynomial.map_id.symm.trans (ArtinSoluble.Z.charpolyRev_pow (.id ℂ) _ 1)
  simp only [pow_one, Multiset.map_id', e Φ hΦ] at k
  simp only [Complex.ofReal_zero, neg_zero, Complex.cpow_zero, mul_one]
  have d : (V.ρ Φ).charpolyRev.eval t = (1 - t • V.ρ Φ).det := (RingHom.map_det (evalRingHom t) _).trans (congrArg _ (by
    ext i j; by_cases h : i = j <;> simp [h, mul_comm t]))
  rw [← k, d, ← LinearMap.det_toLin', ← LinearMap.det_conj _ (.ofTop _ top), map_sub, map_smul, Matrix.toLin'_one]
  rfl

theorem like_of_conj {ψ : RamanujanSelberg.G k n → ℂ} (h : π.IsUnitaryFormOf φ) (h' : π'.IsUnitaryFormOf ψ) (c : π.IsConj 1 π') : Like φ π' := by
  obtain ⟨-, sp, e⟩ := euler_sat hM h
  obtain ⟨-, sp', e'⟩ := euler_sat hM h'
  obtain ⟨N, c⟩ := eventually_atTop.1 (eventually_comap.1 c.frob)
  refine ⟨ψ, h', ?_⟩
  filter_upwards [sp, sp', (Ideal.finite_factors (I := Ideal.span {(N.factorial : 𝓞 k)}) (by simp [N.factorial_ne_zero])).compl_mem_cofinite]
    with w ⟨b, s⟩ ⟨b', s'⟩ big a
  obtain ⟨v, rfl⟩ := place_surjective₃ w
  have c := c _ (le_of_not_ge fun le => big (Ideal.dvd_span_singleton.2 (natCast_mem_place_iff.2 ((v.natCast_mem_iff _).2 (Nat.dvd_factorial v.char_prime.pos le))))) v rfl
  rw [one_smul] at c
  have key {a b} (s t) : a = b := ofRoots_inj ((e' v a s).symm.trans (c.trans (e v b t))) (s.1.trans t.1.symm)
  exact ⟨fun t => key t s ▸ s, fun t => key s' t ▸ s'⟩

theorem Like.euler (h : Like φ π) {v a} (s : SatAt (pl k v) φ a) : π.euler (π.pl v) = Z.ofRoots a := by
  obtain ⟨ψ, is, h⟩ := h
  obtain ⟨-, sp, e⟩ := euler_satAt hM is
  have : ArtinGalois.Aut.SatakeSpan φ ≤ ArtinGalois.Aut.SatakeSpan ψ := Submodule.span_mono fun _ m => ⟨sp, m.2.1, (m.2.2.and h).mono fun _ s a t => s.1 a ((s.2 a).1 t)⟩
  exact e v a (s.imp fun _ s => ⟨this s.1, s.2⟩)

theorem exp_of_unr (pos : 0 < n) (cu : RamanujanSelberg.IsCuspForm φ) (sp : ArtinGalois.Aut.Sph φ) {w} (h : UnrAt w φ) : HasParameterExponent w φ e := fun ar ε r L V par u d =>
  h.elim fun a s => by rw [exp_unr ((((hM.ins.smo k n φ pos ⟨cu, sp⟩).1 ar ε r L _).2.2 V a par).1 s).1 u d, one_pow]

variable {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {η : G.A.Wax →* (PadicHodge.Qp J.p)ˣ} {f : RamanujanSelberg.G G.D.K G.D.N → ℂ}
  (fin : IsOfFinOrder η) (hf : G.A.IsPi η f)
include fin hf

theorem axis_rat {B : Z.Base J.p} (hB : B.Fits) (h : Like f π) {C : Coef J.p} (m : ∀ g ∈ G.D.K.fixingSubgroup, g ∈ grpM G → psiEta η g ∈ C.O)
    {v : QPlace} (hv : v.char ≠ J.p) (i) : (π.H B.ι v).coeff i ∈ C.IntegersInComplexPadic := by
  have np : (J.p : 𝓞 G.D.K) ∉ (pl _ v).asIdeal := fun k => hv (QPlace.char_eq_of_mem J.fp.out (natCast_mem_place_iff.1 k))
  obtain ⟨-, ψ, mem, ne, a, s⟩ := hf.2.2.2 _ np
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, DworkFamily.St.IsFrob G.D.K v.ideal Φ := FrobeniusInertiaGalois₂.exists_frob G.D.K v.ideal
  have e := (hM.seed J G.D G.A η f G.seed.1 G.seed.2.1 fin hf).2.1 _ v.ideal Φ a np ⟨inferInstance, rfl⟩ hΦ ⟨ψ, mem, ne, s⟩
  rw [show ArtinGalois.Fam.hp J a = (Z.ofRoots a).map J.iC.symm.toRingHom by simp [ArtinGalois.Fam.hp, Z.ofRoots, Polynomial.map_multiset_prod]] at e
  rw [Z.Form.H, h.euler hM ⟨ψ, mem, ne, s⟩, coeff_map]
  refine ⟨(G.A.Pol η Φ⁻¹).coeff i, ?_, (hB.ι _).symm.trans (by rw [← e, coeff_map]; exact congrArg _ (J.iC.apply_symm_apply _))⟩
  have k (A : Matrix (Fin J.p) (Fin J.p) (PadicHodge.Qp J.p)) (h : ∀ a b, A a b ∈ C.O) : A.charpolyRev.coeff i ∈ C.O := by
    obtain ⟨A, rfl⟩ : ∃ A' : Matrix _ _ _, A'.map C.O.subtype = A := ⟨fun a b => ⟨_, h a b⟩, rfl⟩
    rw [← Matrix.reverse_charpoly, coeff_reverse, Matrix.charpoly_map, coeff_map]; exact Subtype.prop _
  have d (A : Matrix (Fin J.p) (Fin J.p) (PadicHodge.Qp J.p)) {_ : Decidable (IsUnit A)} (h : ∀ a b, A a b ∈ C.O) (a b) :
      (if h : IsUnit A then h.unit else 1).val a b ∈ C.O := by
    split_ifs
    exacts [h a b, ite_mem.2 ⟨fun _ => C.O.one_mem, fun _ => C.O.zero_mem⟩]
  exact k _ (d _ fun a b => (@ite_mem _ _ _ _ (_) _ _ _).2 ⟨fun h => by
    simpa [psiEta, Main.LayerFamilies.psi, ArtinGalois.Fam.F0.psiEta] using m _ (t_mem G (inv_mem hΦ.1) a b) h, fun _ => C.O.zero_mem⟩)

theorem axis_form (form : ArtinGalois.Fam.DescentsToralLevelZero) : (∀ w, ¬ G.D.LiesAbovePlaceSet₂ G.D.P w → UnrAt w f) ∧ (η = 1 → ∀ w, UnrAt w f) :=
  have ari : G.A.Ari η := ⟨Units.continuous_val.comp (cont_of_fin fin), G.axis.j,
    ((hM.seed J G.D G.A η f G.seed.1 G.seed.2.1 fin hf).2.2 _ G.axis.hj).imp fun _ h => ⟨G.axis.hj, h.1⟩⟩
  (form J G.D G.A η ari G.seed.1 G.seed.2.1 G.D.K ⟨⟨sup_le G.D.hEK G.D.hFK, G.A.onto 1 1 (.inl rfl)⟩, le_sup_left⟩ f (hM.seed J G.D G.A η f G.seed.1 G.seed.2.1 fin hf).1).2.2.imp_right And.left

theorem axis_toral (form : ArtinGalois.Fam.DescentsToralLevelZero) (pw : ∀ g, η g ^ e = 1) (h : Like f π) (v) : ToralAt π v e := by
  obtain ⟨χ, eμ, -, old, fμ, -, -, t⟩ := ((hM.seed J G.D G.A η f G.seed.1 G.seed.2.1 fin hf).2.2 _ G.axis.hj).imp fun _ => And.imp_right And.left
  refine h.toral hf.2.1.1 (t _) ?_
  obtain off | ⟨u, hu, ov⟩ := em' (G.D.LiesAbovePlaceSet₂ G.D.P (pl _ v))
  · exact exp_of_unr hM J.fp.out.pos hf.1 hf.2.1.1 ((axis_form hM fin hf form).1 _ off)
  obtain ⟨-, -, -, ex, uq, -⟩ := hM.weights J G.D c
  obtain ⟨χ', a, b, m, -⟩ := ex _ _ fμ χ.fδ
  rw [uq χ' χ a b] at m
  refine exp_ord ov (old.1.2.2.2.2.2.1 ⟨u, hu⟩ _ ov) fun x => ?_
  have := χ.eq ⟨u, hu⟩ x
  simp only [m, Nat.cast_zero, neg_zero, zpow_zero, finprod_one, mul_one] at this
  rw [← this, eμ]; exact congrArg Units.val (pw _)

end ArtinSoluble.L.Fam.Tr
