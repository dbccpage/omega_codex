import Gln.ArtinConjecture.GaloisFields.Statements.Families.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.WeilDeligne
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.SatakeAndInfinity
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.PullbackCharacter
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.UnramifiedCharacterSums
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodMatrixLaws
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Weil
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
open NumberField Filter Topology
namespace ArtinSoluble.X.D9.CentralCharacterUnits
open ArtinGalois.Fam (IsAlmostSphericalCuspForm IsCentralCharacterAvatar HasEmbeddingParameter HasWt lamOf parOf)
open DworkFamily.St (Ql Gal Rep)
open LocalCorrespondence (lf)
variable {p n : ℕ} [Fact p.Prime] {K : DworkFamily.St.Fld} [NumberField K] {ι : Ql p ≃+* ℂ} {ρ ρ' : DworkFamily.St.Rep p 1} {w : RamanujanSelberg.Pl K}
  {i : DworkFamily.St.Qb →+* (lf w).Kb} {u : (lf w).W} {s : DworkFamily.St.AbsGaloisRat} {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem det_eq {k : Type} [Field k] {A B : Matrix (Fin 1) (Fin 1) k} {X : GL (Fin 1) k} (h : A * X.val = X.val * B) : A 0 0 = B 0 0 := by
  have := congrArg Matrix.det h
  rwa [Matrix.det_mul, Matrix.det_mul, mul_comm, mul_right_inj' X.det_ne_zero, Matrix.det_fin_one, Matrix.det_fin_one] at this

theorem nil {N : Matrix (Fin 1) (Fin 1) ℂ} (h : IsNilpotent N) : N = 0 := by
  simpa [← Matrix.ext_iff, Matrix.trace_fin_one] using (Matrix.isNilpotent_trace_of_isNilpotent h).eq_zero

theorem at_l {V} (h : RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i V 0) (m : RegularReciprocity.St.IsWeilGroupImage i u s) : ι ((ρ s).val 0 0) = V.ρ u 0 0 := by
  obtain ⟨Φ, t, v, X, hΦ, -, -, -, hv, -, -, h⟩ := h
  obtain rfl : v = 1 := Units.ext (sub_eq_zero.1 (nil hv))
  have := h (-LocalCorrespondence.LF.deg u) (Φ ^ LocalCorrespondence.LF.deg u * u) s (by simp [Z.Weil.deg_mul, Z.Weil.deg_zpow, hΦ])
  rw [zpow_neg, inv_mul_cancel_left] at this
  simpa [nil V.nil, LocalCorrespondence.LF.nrm] using det_eq (this m)

theorem at_p {V} (h : RegularReciprocity.St.IsWeilDeligneAtP True ι ρ i V 0) (hρ : DworkFamily.St.IsRep K ρ) (n0 : 0 < n) (fin : ∀ g ∈ Gal K, ρ g ^ n = 1) (hp : (p : 𝓞 K) ∈ w.asIdeal)
    (ov : RegularReciprocity.St.Over w i) (d : LocalCorrespondence.LF.deg u = 0) (m : RegularReciprocity.St.IsWeilGroupImage i u s) : ι ((ρ s).val 0 0) = V.ρ u 0 0 := by
  obtain ⟨j, P, same, e, k⟩ := (RegularReciprocity.LocalGlobal₂.locSan.2 K w).2.2.2.2 p i ov hp
  obtain ⟨γ, ⟨h1, h2, h3⟩, -⟩ := k u
  obtain rfl : s = DworkFamily.St.res j γ := AlgEquiv.ext fun x => i.injective ((m x).trans (h2 x).symm)
  obtain ⟨r, N, wd, tr, -⟩ := h j P same
  have hR := ArtinGaloisProofs.F8k_wd.isLocalRep_pullback same.1 hρ
  obtain ⟨Y, -, hY⟩ := (SemistableCompatibility.A.weilDeligneLaws_holds p).uq _ _ _ _ _ (fun γ => (DworkFamily.St.pullbackToLocalGalois j ρ γ).val) 0 wd
    (LocalCoefficients.Gal.IsPotCrystallineWeilAction.isWD_of_character (ArtinGaloisProofs.F8k_wd.wp_fin hR n0 fun g hg => fin _ hg.2) hR (fun _ _ => rfl) fun _ _ _ _ _ => rfl)
  have dv := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hp)
  rw [Ideal.absNorm_span_natCast, e] at dv
  obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow Fact.out).1 dv
  refine (congrArg ι (det_eq (hY γ h1 ⟨0, 0, h3 f 0 0 hf (by simp [d])⟩))).trans ?_
  simpa [LocalCorrespondence.WD.tr, Matrix.trace_fin_one, LocalCorrespondence.LF.nrm] using tr γ h1 u h2

theorem unique (smo : ArtinGalois.Fam.StrongMultiplicityOneHypothesis) (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) {χ : RamanujanSelberg.G K 1 → ℂ} {cu} (h : ArtinGalois.Aut.Belongs ι ⟨1, one_pos, χ, cu⟩ ρ)
    (k : ArtinGalois.Aut.Belongs ι ⟨1, one_pos, χ, cu⟩ ρ') (m : s ∈ Gal K) : ρ s = ρ' s := by
  have ct {ρ : DworkFamily.St.Rep p 1} (h : DworkFamily.St.IsRep K ρ) : ContinuousOn (fun g => algebraMap _ ℂ_[p] ((ρ g).val 0 0)) (Gal K) :=
    ((continuous_algebraMap _ ℂ_[p]).comp (continuous_id.matrix_elem 0 0)).comp_continuousOn h.2
  simp only [Units.ext_iff, ← Matrix.ext_iff, Fin.forall_fin_one]
  refine (algebraMap _ ℂ_[p]).injective (Z.PadicHeckeCharacter.eq_of_frob (K := K) (ct h.2.1) (ct k.2.1) ?_ s m)
  refine (tendsto_comap.eventually (eventually_ne_atTop p)).mono fun v ne φ fr => ?_
  obtain ⟨W⟩ := Z.Weil.nonempty K v
  have np : (p : 𝓞 K) ∉ (WeilDeligneTheory.ptP K inferInstance v.ideal v.isMaximal).v.asIdeal := fun h => ne <|
    (Nat.prime_dvd_prime_iff_eq v.char_prime Fact.out).1 ((v.natCast_mem_iff p).1 (by simpa using Ideal.mem_comap.1 h))
  generalize (WeilDeligneTheory.ptP K inferInstance v.ideal v.isMaximal).v = w at W np
  obtain ⟨-, σ, loc, -⟩ := ((smo K 1 χ one_pos ⟨cu, h.1⟩).1 ar ε r hL w).1
  refine Set.EqOn.of_subset_closure (s := .range W.θ) (Set.forall_mem_range.2 fun u => ?_) ((ct h.2.1).mono Set.inter_subset_left)
    ((ct k.2.1).mono Set.inter_subset_left) (Set.subset_inter (Set.range_subset_iff.2 fun u => (W.mem u).2) subset_closure) Set.inter_subset_right
    ⟨fr.1, W.dense φ ⟨let ⟨_, a, b⟩ := fr.2; by simpa [mul_mem_cancel_left, mul_mem_cancel_right, pow_mem a.mem_D, zpow_mem a.mem_D] using v.I_le_D b, fr.1⟩⟩
  exact congrArg (algebraMap _ ℂ_[p]) (ι.injective ((at_l ((h.2.2.2 ar ε r hL w σ W.i loc W.isOver).1 np) (W.img u)).trans
    (at_l ((k.2.2.2 ar ε r hL w σ W.i loc W.isOver).1 np) (W.img u)).symm))

variable {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B}

theorem central [IsTotallyComplex K] (smo : ArtinGalois.Fam.StrongMultiplicityOneHypothesis) (hk : ArtinGalois.Fam.InHecke2) (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) {φ : RamanujanSelberg.G K n → ℂ} (n0 : 0 < n) (cu : IsAlmostSphericalCuspForm φ)
    (wt : ∀ e, ∃ P, HasEmbeddingParameter e φ P ∧ P.sum = 0) {ρ} (h : IsCentralCharacterAvatar B φ ρ) (hp : (B.p : 𝓞 K) ∈ w.asIdeal) (ov : RegularReciprocity.St.Over w i) (d : LocalCorrespondence.LF.deg u = 0)
    (m : RegularReciprocity.St.IsWeilGroupImage i u s) {V} (par : ArtinGalois.Aut.HasFiniteLocalParameter r w φ V) : B.iC ((ρ s).val 0 0) = (V.ρ u).det := by
  obtain ⟨χ, c, h1, h2, -, h3⟩ := hk.2.2.2 K n φ n0 cu
  obtain ⟨χ', c', k1, k2⟩ := h
  obtain rfl : χ = χ' := funext fun x => by
    obtain ⟨g, hg⟩ := Function.ne_iff.1 cu.1.ne
    rw [show x = RamanujanSelberg.blockScalarDiagonal 1 x.det by ext i j; simp [RamanujanSelberg.blockScalarDiagonal, Fin.eq_zero]]
    exact mul_right_cancel₀ hg ((h1 _ g).symm.trans (k1 _ g))
  obtain ⟨ρ', ⟨k, k0, fin⟩, bel⟩ := (hk.2.2.1 B K).2 χ c' c.2 fun e => by
    obtain ⟨P, a, b⟩ := wt e; have := h2 e P a; rwa [b] at this
  obtain ⟨V1, ⟨σ, loc, X, -, iso⟩, e⟩ := h3 ar ε r hL w V par
  rw [← e, det_eq (iso u)]
  exact at_p ((k2.2.2.2 ar ε r hL w σ i loc ov).2 hp) k2.2.1 k0 (fun g m => by rw [unique smo hL k2 bel m, fin g m]) hp ov d m

theorem weight {χ : ArtinGalois.Fam.Arith D} (m : ∀ τ, χ.m τ = 0) {φ} (h : HasWt (lamOf χ) φ) (e) : ∃ P, HasEmbeddingParameter e φ P ∧ P.sum = 0 := by
  have rev τ (i : Fin D.N) : (lamOf χ).a τ i.rev = -(lamOf χ).a τ i := by
    have : (i.rev.1 : ℤ) = 2 * B.b - i := by have : D.N = _ := B.hp; rw [Fin.val_rev]; omega
    simp only [ArtinGalois.Fam.RegularWeightTuple.a, lamOf, ArtinGalois.Fam.basic, m, Nat.cast_zero, ite_self, this]; ring
  have flip τ : (parOf (lamOf χ) τ).map (fun x => (-x.1, x.2)) = parOf (lamOf χ) τ := by
    rw [parOf]; nth_rw 1 [← Multiset.map_univ_val_equiv Fin.revPerm]
    simp only [Multiset.map_map, Function.comp_def, Fin.revPerm_apply, rev, mul_neg, neg_neg]
  obtain ⟨τ, hτ⟩ := exists_or.2 (ArtinGaloisProofs.DescentRationality.above_or e)
  refine ⟨parOf (lamOf χ) τ, fun w hw => ?_, ?_⟩
  · have k := h w hw τ
    rw [flip] at k ⊢
    constructor <;> rintro rfl
    exacts [hτ.elim k.1 k.2, hτ.elim k.2 fun a => k.1 (by simpa using a)]
  · have := Equiv.sum_comp Fin.revPerm ((lamOf χ).a τ)
    simp only [Fin.revPerm_apply, rev, Finset.sum_neg_distrib, CharZero.neg_eq_self_iff] at this
    rw [parOf, Finset.sum_map_val]; ext <;> simp [Prod.fst_sum, Prod.snd_sum, ← Finset.mul_sum, this]

theorem det_sum {x} {U : Fin n → LocalCorrespondence.WD x 1} {V : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.IsSum U 0 V) : V.N = 0 ∧ ∀ u, (V.ρ u).det = ∏ j, (U j).ρ u 0 0 := by
  obtain ⟨V', ⟨X, a, b⟩, c, d⟩ := Z.Weil.exists_diagonal h
  exact ⟨by simpa [c] using a.symm, fun u => mul_left_cancel₀ X.det_ne_zero (by rw [← Matrix.det_mul, ← b, d]; simp [mul_comm])⟩

theorem unr {x} {V : LocalCorrespondence.WD x n} (h : V.Unr) {u} (d : LocalCorrespondence.LF.deg u = 0) : V.ρ u = 1 := Matrix.ext_iff_mulVec.2 fun v => by
  have := h.2.ge (Submodule.mem_top (x := v))
  simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf] at this
  simpa [sub_eq_zero, Matrix.sub_mulVec] using this u d

theorem below (w : RamanujanSelberg.Pl D.K) : ∃ v : RamanujanSelberg.Pl D.F, ArtinGalois.Fam.PlaceLiesAbove w v ∧ ∀ a, a ∈ v.asIdeal ↔ algebraMap _ (𝓞 D.K) a ∈ w.asIdeal := by
  obtain ⟨P, mx, e⟩ := ArtinGaloisProofs.F8k_wd.exists_over w
  exact ⟨(WeilDeligneTheory.ptP D.F inferInstance P mx).v, ⟨P, mx, e.symm, rfl⟩, fun a => by rw [e]; rfl⟩

theorem mem_iff {F : Type} [Field F] [NumberField F] (v : RamanujanSelberg.Pl F) (a : 𝓞 F) :
    a ∈ v.asIdeal ↔ IsTopologicallyNilpotent (algebraMap F (v.adicCompletion F) a) :=
  (FinitePlace.norm_lt_one_iff_mem (v := v) (x := a) (K := F)).symm.trans tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.symm

theorem ov {v : RamanujanSelberg.Pl D.F} {w : RamanujanSelberg.Pl D.K} {e : LocalCorrespondence.Ext (lf v) (lf w)} (h : e.Over) : ArtinGalois.Fam.PlaceLiesAbove w v := by
  obtain ⟨v', o, k⟩ := below w
  suffices v.asIdeal ≤ v'.asIdeal by rwa [IsDedekindDomain.HeightOneSpectrum.ext (v.isMaximal.eq_of_le v'.isPrime.ne_top this)]
  exact fun a m => (k a).2 ((mem_iff w _).2 ((congrArg IsTopologicallyNilpotent (h a)).mp (((mem_iff v a).1 m).map (φ := e.f) e.cont)))

open Classical in
theorem ord (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) {lam : ArtinGalois.Fam.RegularWeightTuple D} {v χ w φ V} (h : ArtinGalois.Fam.Ord lam v χ w φ) (tor : ArtinGalois.Fam.Toral w φ) (par : ArtinGalois.Aut.HasFiniteLocalParameter r w φ V)
    {u : (lf w).W} (d : LocalCorrespondence.LF.deg u = 0) {e : LocalCorrespondence.Ext (lf v) (lf w)} (eo : e.Over) {y : (v.adicCompletionIntegers D.F)ˣ}
    (nm : e.nm (ar (lf w) u : (lf w).Kˣ) = y.1.1) : (V.ρ u).det = B.iC (χ (if D.AbP w then y else y⁻¹)) := by
  have k (V' : LocalCorrespondence.WD _ D.N) (a : D.AbP w → V' = V) (b : ¬ D.AbP w → V.IsDual V') : (V'.ρ u).det = B.iC (χ y) := by
    obtain ⟨U, h1, h2, h3, -⟩ := h ar ε r hL V V' par a b
    rw [(det_sum h1).2, Fintype.prod_eq_single (ArtinGalois.Fam.lastIndex₂ D) fun j ne => ?_]
    exacts [h3 e eo y _ nm u rfl, by rw [unr (h2 j ne) d]; rfl]
  split_ifs with ab
  · exact k V (fun _ => rfl) (absurd ab)
  · obtain ⟨V', du⟩ := (tor ar ε r hL V par).elim fun _ h => ArtinGaloisProofs.F13_zero.ex_dual (det_sum h).1
    rw [χ.map_inv, Units.val_inv_eq_inv_val, map_inv₀, ← k V' (absurd · ab) fun _ => du]
    obtain ⟨X, -, h⟩ := du
    have := congrArg Matrix.det (h u)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_right_comm, mul_eq_right₀ X.det_ne_zero] at this
    exact eq_inv_of_mul_eq_one_left this

end CentralCharacterUnits

set_option maxHeartbeats 600000 in
theorem N_Units_holds : ArtinGalois.Fam.F8_cen.N_Units := by
  intro _ up ins _ hS hF B D c 𝔊 φ0 𝓕 unr χ x Fs ρ ⟨cl, lim, inv⟩ cen ar ε r hL w i u s hp ov d img
  obtain ⟨H, C, rfl, h0, -⟩ := up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, key⟩, -⟩ := (hF B D c H C 𝓕.can h0).2 φ0 𝓕
  obtain ⟨f, form, -⟩ := id lim
  have : IsTotallyComplex D.K := let _ := (IntermediateField.inclusion D.hEK).toRingHom.toAlgebra; isTotallyComplex_of_algebra B.E D.K
  have m := ArtinGaloisProofs.F8T_form.m_zero hS χ cl.2.1
  have cu {n φ} (h : ArtinGalois.Fam.IsForm n χ φ) : ArtinGalois.Fam.IsAlmostSphericalCuspForm φ := ⟨h.1, by_contra fun n => by
    obtain ⟨ψ, m, ne, -⟩ := h.2.2.2.2.1
    simp [ArtinGalois.Aut.SatakeSpan, n, ne] at m⟩
  specialize key χ (x.comp (algebraMap _ _)) Fs cl ⟨lim, (form.and inv).mono fun n h => ⟨(cu h.1.1).2, h.2⟩⟩
  refine ⟨ArtinGaloisProofs.F8k_wd.gal_of_img ov img, fun out => ?_, fun v e y eo nm => ?_⟩ <;> refine tendsto_nhds_of_eventually_eq ?_
  all_goals
    filter_upwards [form, cen, key] with n ⟨fm, _⟩ av ⟨_, un, tor⟩
    obtain ⟨⟨V, par⟩, -, sat⟩ := (ins.smo _ _ _ B.fp.out.pos (cu fm)).1 ar ε r hL w
    refine B.iC.injective ((CentralCharacterUnits.central ins.smo ins.hecke hL B.fp.out.pos (cu fm) (CentralCharacterUnits.weight m fm.2.2.1) av hp ov d img par).trans ?_)
  · obtain ⟨v, hv, pv⟩ := CentralCharacterUnits.below w
    obtain ⟨a, ha⟩ := (un w ⟨v, ⟨D.hS0 v ((pv _).2 (by rwa [map_natCast])), fun h => out ⟨v, h, hv⟩⟩, hv⟩).2 (unr w hp)
    rw [CentralCharacterUnits.unr ((sat V a par).1 ha).1 d, Matrix.det_one, map_one]
  · refine (CentralCharacterUnits.ord hL (fm.2.2.2.2.2.1 v w (CentralCharacterUnits.ov eo)) (tor w) par d eo nm).trans (congrArg B.iC ((cl.2.2.2.1 _).trans ?_)).symm
    rw [χ.eq, χ.δ.map_one]
    simp only [m, Nat.cast_zero, neg_zero, zpow_zero, finprod_one, Units.val_one, mul_one]

end ArtinSoluble.X.D9
