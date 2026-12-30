import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.PolesSatoTate
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg Matrix Complex
open GeneralLinearForms.SatakeSystemBackground (Sys)
open GeneralLinearForms.LanglandsGroupStatements (IsWeaklyAutomorphic FunctorialLifts₂.sat FunctorialLifts₂.ps)
open GeneralLinearForms.Local (Has lr LocalRootRules CompletionLanglandsSubgroup LG)
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open Automorphic (IsChar isChar_iff)
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Group.CorrespondenceLemmas
open ModelCorollaries.Statement (Corresponds HasSharpMean toGL)
open GeneralLinearForms.Link
variable {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [IsGalois K N] {W : CommonWitness} {ε : N →+* Qbar} {s m : ℕ} {π : Fin s → CuspidalRep K}

def incl (π : Fin s → CuspidalRep K) (N : Type) [Field N] [Algebra K N] : Compact π × Gal(N/K) →ₜ* (∀ i, GL (Fin (π i).n) ℂ) × Gal(N/K) where
  toMonoidHom := MonoidHom.mk' (fun x => (fun i => toGL (x.1 i), x.2)) fun x y => Prod.ext (funext fun i => map_mul toGL (x.1 i) (y.1 i)) rfl
  continuous_toFun := (continuous_pi fun i => toGL.continuous.comp ((continuous_apply i).comp continuous_fst)).prodMk continuous_snd

variable {φ : W.L.sub (ε.comp (algebraMap K N)) →ₜ* ComplexGroup N π}
def comp (h : IsJointParameter W.L ε φ) (i) : UnitaryRep (W.L.sub (ε.comp (algebraMap K N))) (π i).n where
  toMonoidHom := MonoidHom.mk' (fun z => ⟨((φ z).1 i).val, ((h z).1 i).1⟩) fun z w => Subtype.ext (by simp)
  continuous_toFun := (Units.continuous_val.comp ((continuous_apply i).comp (continuous_fst.comp φ.continuous))).subtype_mk _
omit [IsGalois K N] in
theorem comp_param (h : IsJointParameter W.L ε φ) (i) : W.L.IsParameter _ {π i} (comp h i) := fun z => ((h z).1 i).2.symm

omit [IsGalois K N] in
theorem unitary (h : IsJointParameter W.L ε φ) (r : ComplexGroup N π →ₜ* GL (Fin m) ℂ) : ∃ (ρ : UnitaryRep _ m) (A : GL (Fin m) ℂ), ∀ z, (ρ z).val = (A * r (φ z) * A⁻¹).val := by
  have := ModelCorollaries.Statement.compactSpace_unitary
  obtain ⟨ρ, A, e⟩ := ModelCorollaries.Statement.exists_unitary (r.comp (incl π N))
  let ψ : W.L.sub (ε.comp (algebraMap K N)) →ₜ* Compact π × Gal(N/K) := ⟨MonoidHom.mk' (fun z => (fun i => comp h i z, (φ z).2)) fun z w =>
    Prod.ext (funext fun i => map_mul (comp h i) z w) (by simp), (continuous_pi fun i => (comp h i).continuous).prodMk (continuous_snd.comp φ.continuous)⟩
  exact ⟨ρ.comp ψ, A, fun z => (e (ψ z)).trans (congrArg (fun c => (A * r c * A⁻¹).val) (Prod.ext (funext fun i => Units.ext rfl) rfl : incl π N (ψ z) = φ z))⟩

variable (g : Good K)
include g

variable (W ε π) in
theorem joint_ex : ∃ φ, IsJointParameter (π := π) W.L ε φ := by
  have e (i) : ∃ ρ : UnitaryRep (W.L.sub (ε.comp (algebraMap K N))) (π i).n, W.L.IsParameter _ {π i} ρ := by
    have := parameter W (ε.comp (algebraMap K N)) (P := {π i}) (.inl g)
    rwa [show Isobaric.rank {π i} = (π i).n by simp [Isobaric.rank]] at this
  choose ρ h using e
  obtain ⟨σ, hσ⟩ := ModelCorollaries.Statement.Galois.exists_restriction (E := K) ε (W.M.gal.comp ⟨(W.L.sub (ε.comp (algebraMap K N))).subtype, continuous_subtype_val⟩)
    fun z => (MainStatements₂.Transfers.mem _ _ _).1 z.2
  exact ⟨(incl π N).comp ⟨MonoidHom.mk' (fun z => (fun i => ρ i z, σ z)) fun z w => Prod.ext (funext fun i => map_mul (ρ i) z w) (map_mul σ z w),
    (continuous_pi fun i => (ρ i).continuous).prodMk σ.continuous⟩, fun z => ⟨fun i => ⟨(ρ i z).2, (h i z).symm⟩, hσ z⟩⟩

omit g in
theorem artin (h : IsJointParameter W.L ε φ) {v z} (f : IsFrobenius W.L _ v z) : ModelCorollaries.Statement.IsArtin v (φ z).2 := by
  obtain ⟨p, _, x, γ, pl, dg, e⟩ := f
  let p' : Nat.Primes := ⟨p, Fact.out⟩
  obtain ⟨Q, hQ⟩ := ((W.liftingCondition.named N).2 p' ((W.M.e p').comp (move W.L x ε))).1
  obtain ⟨a, b, c⟩ := Twisted.s_dec K N p' _ Q hQ
  obtain rfl : v = Q.under (𝓞 K) := IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun y => (pl y).trans (a y).symm)
  refine ⟨Q.asIdeal, Q.isPrime, ⟨rfl⟩, ?_⟩
  have := (c (φ z).2 _).2 ⟨γ, by simpa using (Places.hasDegree_iff a γ 1).1 dg, fun y => by
    have u := W.M.usual p' γ (W.M.gal x (ε y))
    have e' : W.M.j p' γ = x * z.val * x⁻¹ := e.symm
    rw [e', ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, AlgEquiv.mul_apply] at u
    exact (congrArg (fun a => W.M.e p' (W.M.gal x a)) ((h z).2 y)).trans u⟩
  rwa [← b] at this

variable (fr : ∀ (F : Type) [Field F] [NumberField F] (ε : F →+* Qbar) (v : Pl F), ∃ z, IsFrobenius W.L ε v z)
include fr

theorem transfer_of (h : IsJointParameter W.L ε φ) {r : ComplexGroup N π →ₜ* GL (Fin m) ℂ} {ρ : UnitaryRep _ m} {A : GL (Fin m) ℂ} (e : ∀ z, (ρ z).val = (A * r (φ z) * A⁻¹).val)
    {Q} (k : W.L.IsParameter _ Q ρ) : IsTransfer r Q := by
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := parameter W (ε.comp (algebraMap K N)) (P := Q) (.inl g)
    simpa using (hσ 1).symm.trans (k 1)
  filter_upwards [ae Q, eventually_all.2 fun i => ae {π i}, eventually_all.2 fun i => ae₁ (π i), ModelCorollaries.Statement.eventually_isConj_artin (E := K) N] with v a b b' c
  obtain ⟨z, f⟩ := fr K (ε.comp (algebraMap K N)) v
  have d (i) {α : Fin (π i).n → ℂ} (hα : Finset.univ.val.map α = (π i).roots v) : IsConj (diagonal α) ((φ z).1 i).val :=
    ModelCorollaries.Statement.isConj_diagonal (comp h i z) ((frob_eig g (comp_param h i) (b i) f).trans (by rw [Sum.roots_single, hα]))
  refine ⟨⟨φ z, fun i => (LanglandsGroupStatements.exists_list _ (b' i).1).imp fun _ hα => ⟨hα, d i hα⟩, artin h f⟩, fun y hy => ?_⟩
  choose u hu using fun i => isConj_iff.1 (ModelCorollaries.Statement.isConj_units (have ⟨_, hα, cj⟩ := hy.1 i; (d i hα).symm.trans cj))
  obtain ⟨τ, hτ⟩ := isConj_iff.1 (c _ _ (artin h f) hy.2)
  obtain rfl : y = (u, τ) * φ z * (u, τ)⁻¹ := Prod.ext (funext fun i => (hu i).symm) hτ.symm
  rw [← frob_eig g k a f, unitaryMatrixEigenvalues, e, map_mul, map_mul, map_inv]
  simp only [Units.val_mul, coe_units_inv, charpoly_units_conj]

omit fr in
theorem transfer_unique (W : CommonWitness) {r : ComplexGroup N π →ₜ* GL (Fin m) ℂ} {Q Q'} (a : IsTransfer r Q) (b : IsTransfer r Q') : Q = Q' :=
  (W.allGoodFieldProperties K g).sum.foundations.unique _ _ ((a.2.and b.2).mono fun _ ⟨⟨⟨c, h⟩, a⟩, _, b⟩ => (a c h).symm.trans (b c h))

theorem transfer (r : ComplexGroup N π →ₜ* GL (Fin m) ℂ) : ∃! Q, IsTransfer r Q := by
  obtain ⟨φ, h⟩ := joint_ex W (W.M.ε N) π g
  obtain ⟨ρ, A, e⟩ := unitary h r
  obtain ⟨Q, k, -⟩ := ((W.laws K g).bijection _).automorphic m ρ
  have t := transfer_of g fr h e k
  exact ⟨Q, t, fun _ t' => transfer_unique g W t' t⟩

theorem joint_lift [Footing] (h : IsJointParameter W.L ε φ) (r : ComplexGroup N π →ₜ* GL (Fin m) ℂ) (Q) (t : IsTransfer r Q) :
    (∀ z, W.L.χ (ε.comp (algebraMap K N)) Q z.val = (r (φ z)).val.trace) ∧ (Q.card = 1 ↔ Simple fun z => (r (φ z)).val) ∧ Q.isobaricPoleOrder 0 = fixedDim fun z => (r (φ z)).val := by
  obtain ⟨ρ, A, e⟩ := unitary h r
  obtain ⟨Q', k, -⟩ := ((W.laws K g).bijection _).automorphic m ρ
  obtain rfl := transfer_unique g W t (transfer_of g fr h e k)
  refine ⟨fun z => ?_, (((W.laws K g).bijection _).cuspidal _ _ ρ k).trans ⟨fun s => ModelCorollaries.Statement.IsIrreducible.of_semiconj s A⁻¹ fun z => ?_,
    fun s => ModelCorollaries.Statement.IsIrreducible.of_semiconj s A fun z => ?_⟩, (pole g k 0).trans (Eq.trans ?_ (ModelCorollaries.Statement.fixed_conj (fun z => r (φ z)) A))⟩
  · rw [k, e, Units.val_mul, Units.val_mul, trace_units_conj]
  · rw [e]; exact congrArg Units.val (by group : A⁻¹ * (A * r (φ z) * A⁻¹) = r (φ z) * A⁻¹)
  · rw [e]; exact congrArg Units.val (by group : A * r (φ z) = (A * r (φ z) * A⁻¹) * A)
  · simp only [e, expImaginaryMul₂, zero_mul, ofReal_zero, exp_zero, one_smul]; rfl

omit fr in
theorem joint_law (h : IsJointParameter W.L ε φ) (n : ∀ i, Normalised (π i)) :
    CompactSpace φ.range ∧ ∀ c : Pl K → φ.range, (∀ᶠ v in cofinite, ∃ z, IsFrobenius W.L _ v z ∧ φ z = c v) → Equidistributed c := by
  have one (z t) (e : z.val = W.M.Z.real t) : φ z = 1 := Prod.ext (funext fun i => Units.ext (congrArg Subtype.val ((normal g (comp_param h i) rfl).1 (n i) z t e)))
    (AlgEquiv.ext fun a => ε.injective (((h z).2 a).trans (by rw [e]; exact congrArg (· (ε a)) (gal_real W t))))
  obtain ⟨L, _, _, Θ, C, Λ, J, kit, on, -, re, co⟩ := labels W (ε.comp (algebraMap K N)) g
  obtain ⟨F, -, -, fr⟩ := kit.flow
  have cp : CompactSpace φ.range := by
    rw [show φ.range = (φ.comp J).range from Subgroup.ext fun y => on.exists]
    exact ModelCorollaries.Statement.SatoTateLaw₂.compactSpace_range fun u t e => one _ t ((re u t).2 e)
  refine ⟨cp, fun c hc => ?_⟩
  let ψ : W.L.sub (ε.comp (algebraMap K N)) →ₜ* φ.range := ⟨φ.toMonoidHom.rangeRestrict, φ.continuous.subtype_mk _⟩
  have sh := ModelCorollaries.Statement.SatoTateLaw₂.sharp_of_surjective (φ := ψ.comp J) (fun u t e => Subtype.ext (one _ t ((re u t).2 e))) (φ.toMonoidHom.rangeRestrict_surjective.comp on)
    (g := fun v => ψ (J (F.Fr v))) (fr.mono fun v f => ⟨_, f, rfl⟩)
  have := @ModelCorollaries.Statement.SatoTateLaw₂.metrizable_GL
  have := ModelCorollaries.Statement.SatoTateLaw₂.metrizable_subgroup φ.range
  have eq := ModelCorollaries.Statement.SatoTateLaw₂.Sharp.equidistributed (g := c) fun d f m cf mean => ModelCorollaries.Statement.SatoTateLaw₂.sharp_congr (sh cf mean) (by
    obtain ⟨σ, cσ, e⟩ := isChar_iff.1 cf
    obtain ⟨Q, k, -⟩ := ((W.laws K g).bijection _).automorphic d (ContinuousMonoidHom.comp ⟨σ, cσ⟩ ψ)
    filter_upwards [co _ _ _ k, fr, hc, ae Q] with v a b ⟨z, f', e'⟩ s
    rw [← e, ← e, LFunctionPoles₂.trace_eq_sum, LFunctionPoles₂.trace_eq_sum, show c v = ψ z from Subtype.ext e'.symm]
    exact congrArg Multiset.sum ((a.2 _ b).trans (frob_eig g k s f').symm))
  exact ⟨eq.1, eq.2⟩

omit fr in
open GeneralLinearForms.GoodFieldModel.LLifts in
theorem absolute (W : CommonWitness) [Algebra K Qbar] (s : ℕ) (F : Fin s → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)] [∀ i, Algebra K (F i)] (P : ∀ i, Isobaric (F i))
    (o : ∀ i, Allowed Good (P i)) :
    ∃ l : W.L.sub (algebraMap K Qbar) →* LGroup K Qbar F fun i => (P i).rank, (Continuous fun z => (l z).left) ∧ (Continuous fun z => (l z).right) ∧
      (∀ z a, (l z).right a = W.L.gal z.val a) ∧ (∀ z i (x : F i →ₐ[K] Qbar), z.val ∈ W.L.sub x.toRingHom → ((l z).left i x).val.trace = W.L.χ x.toRingHom (P i) z.val) ∧
      ∀ (m : ℕ) (r : LGroup K Qbar F (fun i => (P i).rank) →* ComplexUnitaryGroup₂ m), (Continuous fun a : (∀ i, (F i →ₐ[K] Qbar) → ComplexUnitaryGroup₂ (P i).rank) × Gal(Qbar/K) => r ⟨a.1, a.2⟩) →
        ∃! Q : Isobaric K, Q.rank = m ∧ ∀ z, W.L.χ (algebraMap K Qbar) Q z.val = (r (l z)).val.trace := by
  choose ψ tψ using fun i => tr W (ok (o i))
  choose ρ cρ eρ using fun i => isChar_iff.1 (rank (P i) ▸ ((W.liftingCondition.rules (F i)).2.2.1.dim _ _ _ (tψ i) (has (P i))).1)
  let A : W.M.H K →* LGroup K Qbar F fun i => (P i).rank := .mk' (fun u => ⟨fun i x => ρ i (k W.M x u), σ W.M K u⟩) fun u v =>
    SemidirectProduct.ext (funext₂ fun i x => (congrArg (ρ i) (k_mul W.M x u v)).trans (map_mul ..)) (map_mul ..)
  have cl' : Continuous fun u => (A u).left := continuous_pi fun i => continuous_pi fun x => (cρ i).comp (k_cont W.M x)
  have c₀ : W.Carries (y W.M (algebraMap K Qbar)) (algebraMap K Qbar) := gal_y W.M _
  let J := GoodField₂.Group.iso c₀
  have eJ (z) : c W.M K (J z) = z.val := by
    show y W.M (algebraMap K Qbar) * ((y W.M (algebraMap K Qbar))⁻¹ * z.val * y W.M (algebraMap K Qbar)) * (y W.M (algebraMap K Qbar))⁻¹ = _
    group
  have c1 := cl'.comp J.continuous
  have c2 := (σ_cont W.M K).comp J.continuous
  refine ⟨A.comp J.toMulEquiv.toMonoidHom, c1, c2, fun z a => congrArg (fun w => W.M.gal w a) (eJ z), fun z i x h => ?_, fun m r cr => ?_⟩
  · have c' : W.Carries (y W.M x.toRingHom) x.toRingHom := gal_y W.M _
    have n := (GoodField₂.Group.mem c' _).1 h
    have fx : (σ W.M K (J z)).symm.toAlgHom.comp x = x := AlgHom.ext fun b => (σ W.M K (J z)).symm_apply_eq.2 <| .symm <|
      (congrArg (fun w => W.M.gal w (x b)) (eJ z)).trans ((MainStatements₂.Transfers.mem _ _ _).1 h b)
    refine (eρ ..).trans (Eq.trans ?_ ((chi_eq c' (tψ i) _).trans (dite_eq_left n)).symm)
    exact congrArg (ψ i) (Subtype.ext (show (k W.M x (J z)).val = _ by simp only [k, fx, eJ]))
  · obtain ⟨Q, h, u⟩ := ((W.laws K g).bijection _).automorphic m ⟨r.comp (A.comp J.toMulEquiv.toMonoidHom), cr.comp (c1.prodMk c2)⟩
    obtain ⟨τ, hτ⟩ := parameter W (algebraMap K Qbar) (P := Q) (.inl g)
    exact ⟨Q, ⟨by simpa using (hτ 1).symm.trans (h 1), h⟩, fun Q' h' => u Q' h'.2⟩

omit g fr in
theorem characters (W : CommonWitness) (ε : K →+* Qbar) (fa : ∀ (P : Isobaric K) (p : ℕ) [Fact p.Prime] (v), P.rank = 1 → W.L.IsPlace ε p v →
    HasFactor ((W.L.padic p).comp ε) v (fun g => W.L.χ ε P (W.L.fin p g)) (P.roots v)) : Characters W.L ε := by
  refine ⟨fun P h => h ▸ parameter W ε (ok (.inr h)), fun ρ => ?_, fun P h => off W ε (ok (.inr h)), fun P x z h => moved W ε (ok (.inr h)) x z,
    fun P p _ v a γ j h pl s m d => ?_, fa, fun P w ζ h => exponents W ε (ok (.inr h)) w ζ⟩
  · obtain ⟨x, h⟩ := GoodField₂.Group.ex W.toScene ε
    have R := (W.liftingCondition.rules K).2.2.1
    have c : IsChar 1 (Cuspidal.trc (GoodField₂.Group.back h ρ)) := isChar_iff.2 ⟨(GoodField₂.Group.back h ρ).toMonoidHom, (GoodField₂.Group.back h ρ).continuous_toFun, fun _ => rfl⟩
    obtain ⟨γ, t⟩ := W.M.sys K ⟨_, c.continuous⟩ 1 c (.inr rfl)
    obtain ⟨η, n, e⟩ := of_one ((W.M.aut K γ).2 ⟨_, t⟩).1 (((W.M.ex K).and t.2.1).mono fun v ⟨⟨u, hu⟩, a⟩ => by
      have : Cuspidal.trc (GoodField₂.Group.back h ρ) (u ^ 0) = FunctorialLifts₂.ps 0 (γ v) := a u hu 0
      rw [pow_zero, c.map_one] at this
      simpa [FunctorialLifts₂.ps] using this.symm)
    have t' := (R.congr _ _ (Isobaric.roots {η}) t).2 (Sum.roots_single η ▸ e.symm)
    refine ⟨{η}, ⟨by simpa [Isobaric.rank] using n, (param h t' ρ).2 rfl⟩, fun Q k => ?_⟩
    obtain ⟨ψ, u⟩ := tr W (ok (.inr k.1))
    obtain rfl : ψ = ⟨_, c.continuous⟩ := DFunLike.coe_injective ((param h u ρ).1 k.2)
    obtain ⟨η', rfl, -⟩ := single k.1
    have := (R.congr _ _ _ u).1 t'
    rw [Sum.roots_single, Sum.roots_single] at this
    rw [unique₁ this]
  · let p' : Nat.Primes := ⟨p, Fact.out⟩
    have pl' : Local.PlaceOf ((W.M.e p').comp ε) v := pl
    exact (fin W ε (ok (.inr h)) p' γ).trans (W.liftingCondition.good K _ _ (has P) (ok (.inr h)) p' _ v a pl' ((sat ..).2 s) γ ((fin_mem W ε p' γ).1 m) j
      ((Places.hasDegree_iff pl' γ j).1 d))

end GeneralLinearForms.MainStatements₂.Group.CorrespondenceLemmas
