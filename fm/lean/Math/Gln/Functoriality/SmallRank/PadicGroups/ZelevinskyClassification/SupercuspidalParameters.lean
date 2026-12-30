import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.DualQuotients
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.ZelevinskyClassification
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open CM (good_iso)
variable {x : Pt} {n n' m m' : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
theorem transf (Q : ∀ n, Rp (GLv (Fin n) x.v) → Prop) (hQ : ∀ n a b, IsIsomorphicRep a b → Q n a → Q n b) (e : Fin n' ≃ Fin n) {ρ ρ'}
    (h : IsIsomorphicRep (reidx e ρ) ρ') (q : Q n ρ) : Q n' ρ' := by
  obtain rfl : n' = n := by simpa using Fintype.card_congr e
  exact hQ _ _ _ (tr (sy (reidx_perm_iso e ρ)) h) q
theorem exists_reindexToFin_iso (e : ι' ≃ ι) {ρ : Rp (GLv ι x.v)} {ρ'} (h : IsIsomorphicRep (reidx e ρ) ρ') : ∃ f, IsIsomorphicRep (reidx f (reindexToFin ρ)) (reindexToFin ρ') :=
  ⟨(Fintype.equivFin ι').symm.trans (e.trans (Fintype.equivFin ι)), tr (rx2 _ _ ((Fintype.equivFin ι').symm.trans e) ρ)
    (tr (sy (rx2 e _ _ ρ)) (iso_reidx_of_iso _ h))⟩
theorem sc_th {σ : Rp (GLv (Fin n) x.v)} (h : SC σ) : SC (th σ) := ⟨h.1, good_reidx _ (good_dual₂ h.2.1), supercuspidal_reidx _ fun c ⟨b, hb⟩ y => by
  have := (cusp_of h.2.2 (-fun a => if a ≤ c then 1 else 0) trivial fun k => by
    simpa [hb.not_ge] using k c b trivial).ge (Submodule.mem_top (x := y))
  refine Submodule.span_mono ?_ this
  rintro _ ⟨u, hu, y', rfl⟩
  exact ⟨it u, mem_unipotentRadicalGL.2 fun a b l => (mem_unipotentRadicalGL.1 (inv_mem hu) b a (by simpa using l)).trans (by simp [one_apply, eq_comm]), y', rfl⟩⟩
theorem isDual_reidx (e : ι' ≃ ι) {ρ ρ' : Rp (GLv ι x.v)} : IsDual ρ ρ' → IsDual (reidx e ρ) (reidx e ρ') :=
  fun ⟨B, a, b⟩ => ⟨B, a, fun _ => b _⟩
theorem dual_tw {ρ ρ' : Rp (GLv ι x.v)} (z) : IsDual ρ ρ' → IsDual (ρ.tw (-z)) (ρ'.tw z) := fun ⟨B, a, b⟩ => ⟨B, a, fun g y y' => by
  show B ((‖g.val.det‖ : ℂ) ^ (-z) • ρ.π g y) ((‖g.val.det‖ : ℂ) ^ z • ρ'.π g y') = B y y'
  simp [b, ← mul_assoc, ← Complex.cpow_add _ _ (norm_det_ne_zero g)]⟩
theorem cc_uniq {ρ : Rp (GLv ι x.v)} (g : ρ.Good) {ω ω'} (h : IsLocalCentralCharacter ρ ω) (h' : IsLocalCentralCharacter ρ ω') : ω = ω' :=
  have := g.2.1
  MonoidHom.ext fun a => Units.ext (smul_left_injective ℂ (one_ne_zero (α := Module.End ℂ ρ.Y)) ((h a).symm.trans (h' a)))
theorem cc_iso (e : ι' ≃ ι) {ρ : Rp (GLv ι x.v)} {ρ'} {ω} : IsIsomorphicRep (reidx e ρ) ρ' → IsLocalCentralCharacter ρ ω → IsLocalCentralCharacter ρ' ω := fun ⟨f, hf⟩ h a =>
  LinearMap.ext fun y => by
  obtain ⟨y, rfl⟩ := f.surjective y
  rw [← hf, reidx_pi, show rx e (GeneralLinearGroup.scalar _ a) = GeneralLinearGroup.scalar _ a from
    Units.ext (Matrix.ext fun a b => by simp [reindexGL_val₅, GeneralLinearGroup.scalar, diagonal_apply]), h a]
  exact map_smul f _ _
def HasDeterminantCharacter₂ (x : Pt) (θ : CharactersWithLocalConditions.G → ℂ) (d : x.W → ℂ) : Prop :=
  ∀ w : x.W, ∃ M : Multiset ℂ, (∀ k : ℕ, (M.map (· ^ k)).sum = θ (w ^ k : x.W)) ∧ M.prod = d w
theorem dt_character_det (ρ : x.W →* WeilDeligneTheory.Mat n ℂ) : HasDeterminantCharacter₂ x (ch ρ) fun w => (ρ w).det := fun w =>
  ⟨_, fun k => by rw [← tr_pow, ← map_pow]; exact (subgroupExtendByZero_of_mem₂ (fun g => (ρ g).trace) (w ^ k).2).symm, (det_eq_prod_roots_charpoly _).symm⟩
theorem HasDeterminantCharacter₂.uniq {θ d d'} (h : HasDeterminantCharacter₂ x θ d) (h' : HasDeterminantCharacter₂ x θ d') : d = d' := funext fun w => by
  obtain ⟨M, a, b⟩ := h w; obtain ⟨M', a', b'⟩ := h' w
  rw [← b, ← b', psum_inj fun k => (a k).trans (a' k).symm]
theorem HasDeterminantCharacter₂.sum {α : Type} (s : Finset α) {θ : α → CharactersWithLocalConditions.G → ℂ} {d : α → x.W → ℂ} (h : ∀ i, HasDeterminantCharacter₂ x (θ i) (d i)) : HasDeterminantCharacter₂ x (∑ i ∈ s, θ i) (∏ i ∈ s, d i) := fun w => by
  choose M a b using fun i => h i w
  exact ⟨∑ i ∈ s, M i, fun k => by
    rw [show Multiset.map _ (∑ i ∈ s, M i) = _ from map_sum (Multiset.mapAddMonoidHom fun y : ℂ => y ^ k) M s, Multiset.sum_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => a i k, by simp [Multiset.prod_sum, b]⟩
def CentralCharacterIsDeterminant (ρ : Rp (GLv ι x.v)) (θ : CharactersWithLocalConditions.G → ℂ) (u : ℝ) : Prop :=
  ∀ ω, IsLocalCentralCharacter ρ ω → HasDeterminantCharacter₂ x θ (fun w => ω (weilReciprocityMap x w)) ∧ ∀ z, ‖(ω z : ℂ)‖ = ‖(z : x.K)‖ ^ u
theorem CentralCharacterIsDeterminant.iso (e : ι' ≃ ι) {ρ : Rp (GLv ι x.v)} {ρ'} (g : ρ.Good) (i : IsIsomorphicRep (reidx e ρ) ρ') {θ u} (h : CentralCharacterIsDeterminant ρ θ u) : CentralCharacterIsDeterminant ρ' θ u := fun ω c => by
  obtain ⟨ω', c'⟩ := Lt.exists_isLocalCentralCharacter g
  obtain rfl := cc_uniq (good_iso (sy i) (good_reidx e g)) c (cc_iso e i c')
  exact h _ c'
theorem CentralCharacterIsDeterminant.quo {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {ρ} (g : ∀ i, (π i).Good) (g' : Rp.Good ρ) (q : Quo (ParabolicInducedSpace β π 0) ρ)
    {θ : Fin β.r → CharactersWithLocalConditions.G → ℂ} {u : Fin β.r → ℝ} (h : ∀ i, CentralCharacterIsDeterminant (π i) (θ i) (u i)) : CentralCharacterIsDeterminant ρ (∑ i, θ i) (∑ i, u i) := fun ω c => by
  choose ω' c' using fun i => Lt.exists_isLocalCentralCharacter (g i)
  obtain rfl := cc_uniq g' c (cc_quo q c')
  refine ⟨?_, fun z => by simp [fun i => (h i _ (c' i)).2, Real.rpow_sum_of_pos (norm_pos_iff.2 z.ne_zero)]⟩
  convert HasDeterminantCharacter₂.sum Finset.univ fun i => (h i _ (c' i)).1 using 1
  funext w; simp
variable {s : ∀ n, Rp (GLv (Fin n) x.v) → (x.W →* WeilDeligneTheory.Mat n ℂ)}
def Pc (s : ∀ n, Rp (GLv (Fin n) x.v) → (x.W →* WeilDeligneTheory.Mat n ℂ)) (σ : Rp (GLv (Fin n) x.v)) (c : BoundedIrreducibleWeilCharacter x.k x.P × ℝ) : Prop :=
  SC σ ∧ ch (s n σ) = c.1.1 * WeilDeligneTheory.nrm x.k x.P c.2
variable {σ : Rp (GLv (Fin m) x.v)} {σ' : Rp (GLv (Fin m') x.v)} {c c' : BoundedIrreducibleWeilCharacter x.k x.P × ℝ}
theorem Pc.uniq (h : Pc s σ c) (h' : Pc s σ c') : c = c' := (li0 weil x).injective (h.2.symm.trans h'.2)
theorem isB_character_of_smooth {τ : x.W →* WeilDeligneTheory.Mat n ℂ} (h : WeilDeligneTheory.Smooth τ) : IsSmoothCharacterBounded False x.k x.P n (ch τ) := ⟨τ, h, False.elim, rfl⟩
theorem Z1 (k) (t g) : Z x {((c.1, k), c.2)} t g = (c.1.1 * WeilDeligneTheory.nrm x.k x.P c.2) g * sg k t := by rw [Z_single]; rfl
theorem exists_parQ_eq_singleton (W : WeilGroupTheorems) {χ : x.Kˣ →* ℂˣ} (h : Continuous χ) : ∃ b u, parameterOfQuasicharacter x χ = {((b, 0), u)} := by
  obtain ⟨τ, a, e⟩ := (W.rc.ch1 x _).2 ⟨χ, h, rfl⟩
  obtain ⟨c, hc⟩ := irr_form' weil a (irred_one τ)
  exact ⟨c.1, c.2, Z_inj weil x (funext fun t => funext fun g => by
    rw [Z1, symPowTrace_zero, mul_one, ← hc, parameterOfQuasicharacter, e]; exact invariant_parameterOfCharacter weil x (isB_character_of_smooth a) t g)⟩
variable (W : WeilGroupTheorems) (S : IsSch x s)
include S
theorem exists_cuspidalParameter (h : SC σ) : ∃ c, Pc s σ c := (irr_form' weil (S.irr _ _ h).1 (S.irr _ _ h).2).imp fun _ e => ⟨h, e⟩
theorem Pc.dim (h : Pc s σ c) : (locOf x).dim (c.1, 0) = m := by
  have := congrFun h.2 1
  rw [(isB_character_of_smooth (S.irr _ _ h.1).1).one] at this
  have e := dim_val x (c.1, 0)
  simp only [Pi.mul_apply, WeilDeligneTheory.nrm, deg_one weil, Int.cast_zero, zero_mul, Complex.cpow_zero, mul_one] at this
  rw [← this] at e; exact Nat.cast_injective (R := ℂ) (e.trans (by simp))
theorem Pc.inj (h : Pc s σ c) (h' : Pc s σ' c) : ∃ e, IsIsomorphicRep (reidx e σ) σ' := by
  obtain rfl := (h.dim S).symm.trans (h'.dim S)
  exact ⟨.refl _, tr (reidx_perm_iso _ _) ((S.inj _ _ _ h.1 h'.1).2 (h.2.trans h'.2.symm))⟩
theorem Pc.iso (h : Pc s σ c) (e) (i : IsIsomorphicRep (reidx e σ) σ') : Pc s σ' c :=
  transf (fun _ σ => Pc s σ c) (fun _ _ _ i h => ⟨Supercuspidal₂.iso h.1 i, ((S.inj _ _ _ h.1 (Supercuspidal₂.iso h.1 i)).1 i).symm.trans h.2⟩) e i h
theorem cuspidalParameter_surjective (c : BoundedIrreducibleWeilCharacter x.k x.P × ℝ) : ∃ (m : ℕ) (σ : Rp (GLv (Fin m) x.v)), Pc s σ c := by
  obtain ⟨d, τ, a, i, -, e⟩ := c.1.2
  obtain ⟨σ, h, k⟩ := S.surj d _ (a.tw weil c.2) (i.tw _)
  exact ⟨d, σ, h, by rw [k, character_twist_weilNormHom, e]⟩
theorem Pc.dual {σ' : Rp (GLv (Fin m) x.v)} (h : Pc s σ c) (h' : SC σ') (d : IsDual σ σ') : Pc s σ' (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.du0 c.1, -c.2) :=
  ⟨h', funext fun g => by
    have := Z_dual weil x {((c.1, 0), c.2)} 1 g
    rw [Z1, show dualP _ = ({((LocalHarmonicAnalysis.BernsteinZelevinskyTheory.du0 c.1, 0), -c.2)} : Par x) from rfl, Z1 (c := (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.du0 c.1, -c.2)), symPowTrace_zero, mul_one, mul_one] at this
    rw [S.dual _ _ _ h.1 h' d, h.2, this]⟩
theorem Pc.par (h : Pc s σ c) (h' : Pc s σ' c') : parameterOfCharacter x (ch (s _ σ) * ch (s _ σ')) = tenP (l := locOf x) {((c.1, 0), c.2)} {((c'.1, 0), c'.2)} :=
  Z_inj weil x (funext fun t => funext fun g => by
    rw [z_tenP weil, Z1, Z1, symPowTrace_zero, mul_one, mul_one, ← h.2, ← h'.2]
    exact invariant_parameterOfCharacter weil x ((isB_character_of_smooth (S.irr _ _ h.1).1).mul (isB_character_of_smooth (S.irr _ _ h'.1).1)) t g)
include W
theorem Pc.twC (h : Pc s σ c) {χ : x.Kˣ →* ℂˣ} (k : Continuous χ) (h' : Pc s (twC σ (χ.comp GeneralLinearGroup.det)) c') (j) :
    tenP (l := locOf x) {((c.1, j), c.2)} (parameterOfQuasicharacter x χ) = {((c'.1, j), c'.2)} := Z_inj weil x (funext fun t => funext fun g => by
  rw [z_tenP weil, Z1, Z1, ← h'.2, S.tw _ _ _ h.1 k, h.2, show Z x (parameterOfQuasicharacter x χ) t g = _ from
    invariant_parameterOfCharacter weil x (isWeilCharacter_iff.1 ((W.rc.ch1 x _).2 ⟨χ, k, rfl⟩)) t g]
  simp only [Pi.mul_apply]; ring)
theorem Pc.tw (h : Pc s σ c) (t : ℝ) : Pc s (σ.tw t) (c.1, c.2 + t) := ⟨sc_tw h.1 _, by
  rw [tw_eq, S.tw _ _ _ h.1 (E.continuous_normQuasicharacter _), h.2, ← one_mul (E.om x t), E.character_mul_normQuasicharacter W.rc, chQ_one_eq_triv]
  funext g
  by_cases hg : g ∈ x.W
  · simp [nrm_add weil, show WeilDeligneTheory.triv x.W g = 1 from trivialIrreducibleWeilCharacter_apply hg, mul_assoc]
  · simp [BoundedIrreducibleWeilCharacter.not_mem _ hg]⟩
theorem Pc.cc (h : Pc s σ c) : CentralCharacterIsDeterminant σ (c.1.1 * WeilDeligneTheory.nrm x.k x.P c.2) (m * c.2) := fun ω k => by
  have d := dt_character_det (s _ σ)
  rw [funext (S.cc _ _ _ h.1 k), h.2] at d
  refine ⟨d, fun z => ?_⟩
  obtain ⟨w, rfl⟩ := W.rc.surj x z
  obtain ⟨e, ρ, a, -, b, hρ⟩ := c.1.2
  have hd : m = e := by
    have := (IsSmoothCharacterBounded.one (b := False) ⟨ρ, a, False.elim, hρ⟩)
    simpa [locOf, this] using (h.dim S).symm
  have d' := dt_character_det (twR (weilNormHom weil x c.2) ρ)
  rw [character_twist_weilNormHom, ← hρ] at d'
  rw [congrFun (d.uniq d') w, twistRep_apply₅, det_smul, norm_mul,
    Ld.det_bdd b, norm_pow, SymplecticTransfer.norm_of_val _ (W.rc.val x w), q_eq, show weilNormHom weil x c.2 w = WeilDeligneTheory.nrm x.k x.P c.2 w from rfl,
    norm_nrm weil, mul_one, ← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    ← Real.rpow_mul (Nat.cast_nonneg _), hd]
  simp only [Fintype.card_fin, Complex.ofReal_re]; congr 1; ring
end AutomorphicRepresentationsGL.ZelevinskyClassification
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.ZelevinskyClassification
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open CM (good_iso)
open LocalHarmonicAnalysis.BernsteinZelevinskyTheory (dl1 du0 sum_card)
variable {x : Pt} {n n' m m' : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {s : ∀ n, Rp (GLv (Fin n) x.v) → (x.W →* WeilDeligneTheory.Mat n ℂ)} {σ : Rp (GLv (Fin m) x.v)} {σ' : Rp (GLv (Fin m') x.v)}
  {ρ ρ' : Rp (GLv (Fin n) x.v)} {k : ℕ} {a a' : LocalHarmonicAnalysis.BernsteinZelevinskyTheory.Sg x}
theorem seg_iso (h : IsIsomorphicRep ρ ρ') : IsSeg σ k ρ → IsSeg σ k ρ' := fun ⟨a, b, β, π, c, d, q⟩ =>
  ⟨a, good_iso (sy h) b, β, π, c, d, quo_iso q h⟩
theorem seg_congr (e) (h : IsIsomorphicRep (reidx e σ) σ') (g : SC σ) : IsSeg σ' k ρ → IsSeg σ k ρ := fun ⟨_, b, β, π, c, d, q⟩ => by
  choose f hf using d
  exact ⟨g, b, β, fun i => reidx ((f i).trans e) σ, c, fun i => ⟨_, rfl⟩, quo_congr (fun i => by
    rw [hf]; exact tr (iso_reidx_of_iso _ (sy h)) (rx2 _ _ _ _)) q⟩
theorem rb {r : ℕ} (h : r = k + 1) (i : Fin r) : -rhoB r i = ((i.val - k / 2 : ℝ) : ℂ) := by simp [rhoB, h]
theorem sum_sub_half_eq_zero {r : ℕ} (h : r = k + 1) : ∑ i : Fin r, (i.val - k / 2 : ℝ) = 0 := by
  subst h
  have := congrArg (Nat.cast (R := ℝ)) (Finset.sum_range_id_mul_two (k + 1))
  rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun i => (i : ℝ))]
  simp at this ⊢; linarith
theorem seg_ex (h : SC σ) (hn : n = m * (k + 1)) : ∃ ρ : Rp (GLv (Fin n) x.v), IsSeg σ k ρ := by
  obtain ⟨β, u, e1, c, -⟩ := AutomorphicComparison.exists_blocks (n := n) (Multiset.replicate (k + 1) ()) (fun _ => m) (fun _ => 0)
    (fun _ _ => h.1) (by simp [hn, mul_comm, mul_add, add_comm])
  let f : ∀ i, β.B i ≃ Fin m := fun i => Fintype.equivFinOfCardEq (c i)
  obtain ⟨ρ, g, q⟩ := Ld.ex_quo (β := β) (z := fun i => -rhoB β.r i) fun i => good_reidx (f i) h.2.1
  exact ⟨ρ, h, g, β, _, by simpa [AutomorphicComparison.sum_sing] using (congrArg Multiset.card e1).symm, fun i => ⟨_, rfl⟩, q⟩
theorem one_quo (h : 0 < n) (g : ρ.Good) : Quo (ParabolicInducedSpace (Ld.β1 h) (fun i => reidx (Ld.e1 h i) ρ) 0) ρ :=
  let ⟨e, he⟩ := Ld.one_iso h g; AutomorphicComparison.quo_of _ e.toLinearMap e.surjective he
theorem seg_self (h : SC σ) : IsSeg σ 0 σ := ⟨h, h.2.1, Ld.β1 h.1, _, rfl, fun i => ⟨_, rfl⟩, by
  rw [show (fun i => -rhoB (Ld.β1 h.1).r i) = 0 from funext fun i => (rb (k := 0) rfl i).trans (by
    rw [Subsingleton.elim (α := Fin 1) i 0]; simp)]
  exact one_quo h.1 h.2.1⟩
def IsSegmentWithParameter (s : ∀ n, Rp (GLv (Fin n) x.v) → (x.W →* WeilDeligneTheory.Mat n ℂ)) (ρ : Rp (GLv (Fin n) x.v)) (a : LocalHarmonicAnalysis.BernsteinZelevinskyTheory.Sg x) : Prop :=
  ∃ (m : ℕ) (σ : Rp (GLv (Fin m) x.v)), IsSeg σ a.1.2 ρ ∧ Pc s σ (a.1.1, a.2)
theorem IsSegmentWithParameter.good : IsSegmentWithParameter s ρ a → ρ.Good := fun ⟨_, _, h, _⟩ => h.2.1
theorem IsSegmentWithParameter.iso {ρ' : Rp (GLv (Fin n') x.v)} (h : IsSegmentWithParameter s ρ a) (e) (i : IsIsomorphicRep (reidx e ρ) ρ') : IsSegmentWithParameter s ρ' a :=
  transf (fun _ ρ => IsSegmentWithParameter s ρ a) (fun _ _ _ i ⟨m, σ, h, k⟩ => ⟨m, σ, seg_iso i h, k⟩) e i h
variable (W : WeilGroupTheorems) (S : IsSch x s)
include S
theorem IsSegmentWithParameter.dim : IsSegmentWithParameter s ρ a → (locOf x).dim a.1 = n := fun ⟨m, σ, ⟨_, _, β, π, c, d, _⟩, p⟩ => by
  choose f _ using d
  have := p.dim S
  rw [← sum_card β, Finset.sum_congr rfl fun i _ => Fintype.card_congr (f i)]
  simp only [locOf] at this ⊢
  simp [c, ← this, mul_comm]
theorem sq_ex (a : LocalHarmonicAnalysis.BernsteinZelevinskyTheory.Sg x) (h : (locOf x).dim a.1 = n) : ∃ ρ : Rp (GLv (Fin n) x.v), IsSegmentWithParameter s ρ a := by
  obtain ⟨m, σ, p⟩ := cuspidalParameter_surjective S (a.1.1, a.2)
  obtain ⟨ρ, q⟩ := seg_ex (n := n) (k := a.1.2) p.1 (by rw [← h, ← p.dim S]; simp [locOf])
  exact ⟨ρ, m, σ, q, p⟩
theorem IsSegmentWithParameter.inj (Z : ZelevinskySegmentUniqueQuotient) : IsSegmentWithParameter s ρ a → IsSegmentWithParameter s ρ' a → IsIsomorphicRep ρ ρ' := fun ⟨_, _, h, p⟩ ⟨_, _, h', p'⟩ =>
  let ⟨e, i⟩ := p.inj S p'; (Z x _ _ _ _ _ _ h).1 (seg_congr e i p.1 h')
include W
theorem IsSegmentWithParameter.dual (Z : ZelevinskySegmentUniqueQuotient) (g : ρ'.Good) (d : IsDual ρ ρ') : IsSegmentWithParameter s ρ a → IsSegmentWithParameter s ρ' (dl1 a) := fun ⟨m, σ, ⟨h, b, β, π, c, f, q⟩, p⟩ => by
  choose f hf using f
  obtain rfl := funext hf
  have d0 := (Ld.sc_unit h (W.psi.std x).2.1 (W.psi.std x).2.2).2
  have h' := sc_th h
  rw [← induced_twist_zero_eq] at q
  obtain ⟨τ, g1, d1, e⟩ := quo_dual (π' := fun i => (reidx (f i) (th σ)).tw (rhoB β.r i)) (fun i => good_tw (good_reidx _ h.2.1) _)
    (fun i => good_tw (good_reidx _ h'.2.1) _) (fun i => dual_tw _ (isDual_reidx _ d0)) b q
  rw [induced_twist_zero_eq] at e
  obtain ⟨Δ, g2, q2⟩ := Ld.ex_quo (β := β) (z := fun i => -rhoB β.r i) fun i => good_reidx (f i) h'.2.1
  have i : IsSeg (th σ) a.1.2 Δ := ⟨h', g2, β, _, c, fun i => ⟨_, rfl⟩, q2⟩
  exact ⟨m, th σ, seg_iso (tr ((Z x _ _ _ _ _ τ i).2 β _ c (fun i => ⟨_, rfl⟩) g1 e) (dual_uniq b g1 g d1 d)) i, p.dual S h' d0⟩
theorem IsSegmentWithParameter.uniq : IsSegmentWithParameter s ρ a → IsSegmentWithParameter s ρ a' → a = a' := fun ⟨m, σ, ⟨h, b, β, π, c, f, q⟩, p⟩ ⟨m', σ', ⟨h', _, β', π', c', f', q'⟩, p'⟩ => by
  choose f hf using f
  obtain rfl := funext hf
  choose f' hf' using f'
  obtain rfl := funext hf'
  rw [← induced_twist_zero_eq] at q q'
  obtain ⟨e, he⟩ := bernsteinZelevinsky_cuspidal_support x n ρ β β' _ _ b
    (fun i => ⟨good_tw (good_reidx _ h.2.1) _, sc_iso (reidx_twist_iso ..) (supercuspidal_reidx _ (sc_tw h _).2.2)⟩)
    (fun i => ⟨good_tw (good_reidx _ h'.2.1) _, sc_iso (reidx_twist_iso ..) (supercuspidal_reidx _ (sc_tw h' _).2.2)⟩)
    (subquotient_of_quotient (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) q) (subquotient_of_quotient (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) q')
  have k : ∀ i, (a.1.1, a.2 + (i.val - a.1.2 / 2 : ℝ)) = (a'.1.1, a'.2 + ((e i).val - a'.1.2 / 2 : ℝ)) := fun i => by
    obtain ⟨u, hu⟩ := he i
    rw [rb c, rb c'] at hu
    refine ((p.tw W S _).iso S ((f' (e i)).symm.trans (u.trans (f i))) ?_).uniq (p'.tw W S _)
    exact tr (sy (rx2 (u.trans (f i)) (f' (e i)).symm _ _)) (tr (iso_reidx_of_iso _ (tr (sy (rx2 (f i) u _ _))
      (tr (iso_reidx_of_iso u (reidx_twist_iso ..)) (tr hu (sy (reidx_twist_iso ..)))))) (reidx_reidx_iso _ _ _))
  have e1 : a.1.2 = a'.1.2 := by have := Fintype.card_congr e; simp at this; omega
  have e2 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => (Prod.ext_iff.1 (k i)).2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_sub_half_eq_zero c, e.sum_comp fun j => (j.val - a'.1.2 / 2 : ℝ), sum_sub_half_eq_zero c'] at e2
  exact Prod.ext (Prod.ext (Prod.ext_iff.1 (k ⟨0, by omega⟩)).1 e1) (by
    simp only [Finset.sum_const, add_zero, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e2
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (by omega)) e2)
theorem IsSegmentWithParameter.twC {χ : x.Kˣ →* ℂˣ} (k : Continuous χ) : IsSegmentWithParameter s ρ a → ∃ a', IsSegmentWithParameter s (twC ρ (χ.comp GeneralLinearGroup.det)) a' ∧
    tenP (l := locOf x) {a} (parameterOfQuasicharacter x χ) = {a'} := fun ⟨m, σ, ⟨h, b, β, π, c, f, q⟩, p⟩ => by
  choose f hf using f
  obtain rfl := funext hf
  obtain ⟨c', p'⟩ := exists_cuspidalParameter S (supercuspidal_charTwist h k)
  exact ⟨((c'.1, a.1.2), c'.2), ⟨m, _, ⟨p'.1, good_charTwist b k, β, _, c, fun i => ⟨f i, rfl⟩,
    quotient_induced_charTwist k (fun i => sy (reidx_charTwist_iso ..)) q⟩, p'⟩, p.twC W S k p' _⟩
theorem IsSegmentWithParameter.cc : IsSegmentWithParameter s ρ a → CentralCharacterIsDeterminant ρ (chP x {a}) (n * a.2) := fun h => by
  have dn := h.dim S
  obtain ⟨m, σ, ⟨h, b, β, π, c, f, q⟩, p⟩ := h
  choose f hf using f
  obtain rfl := funext hf
  rw [← induced_twist_zero_eq] at q
  have := CentralCharacterIsDeterminant.quo (fun i => good_tw (good_reidx _ h.2.1) _) b q fun i => by
    rw [rb c]; exact ((p.tw W S _).cc W S).iso (f i) (good_tw h.2.1 _) (reidx_twist_iso ..)
  convert this using 1
  · show chP x {a} = ∑ i : Fin β.r, a.1.1.1 * WeilDeligneTheory.nrm x.k x.P ((a.2 + (i.val - a.1.2 / 2) : ℝ) : ℂ)
    rw [← Finset.mul_sum, show chP x {a} = a.1.1.1 * seg x a.1.2 a.2 from Multiset.sum_singleton _, seg,
      ← Finset.sum_range_reflect, ← c, Finset.sum_range]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
    have : i.val ≤ a.1.2 := by omega
    rw [show β.r - 1 - i.val = a.1.2 - i.val by omega, Nat.cast_sub this]; push_cast; ring
  · have := p.dim S
    simp only [locOf] at this dn
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, sum_sub_half_eq_zero c]
    simp [c, ← dn, ← this]; ring
end AutomorphicRepresentationsGL.ZelevinskyClassification
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.ZelevinskyClassification
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open CM (good_iso)
open LocalHarmonicAnalysis.BernsteinZelevinskyTheory (dl1 du0 sum_card)
variable {x : Pt} {n n' m m' : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {s : ∀ n, Rp (GLv (Fin n) x.v) → (x.W →* WeilDeligneTheory.Mat n ℂ)} {ρ ρ₁ : Rp (GLv ι x.v)} {ρ' : Rp (GLv ι' x.v)} {a a' : IrrF x × ℝ}
  {φ φ' : WeilDeligneTheory.Par x}
theorem back (h : IsIsomorphicRep (reindexToFin ρ) (reindexToFin ρ₁)) : IsIsomorphicRep ρ ρ₁ :=
  tr (sy (reidx_reidx_iso _ (Fintype.equivFin ι) ρ)) (tr (iso_reidx_of_iso _ h) (reidx_reidx_iso _ _ ρ₁))
theorem zero_iso {ρ ρ' : Rp (GLv (Fin 0) x.v)} (g : ρ.Good) (g' : ρ'.Good) : IsIsomorphicRep ρ ρ' := by
  have k : ∀ ρ : Rp (GLv (Fin 0) x.v), ρ.Good → IsIsomorphicRep (triv _) ρ := fun ρ g => by
    obtain ⟨y, hy⟩ := @exists_ne _ g.2.1 0
    refine Red.repIso_of_intertwiner_ne_zero good_triv g (T := LinearMap.toSpanSingleton ℂ _ y) (fun h c _ => ?_) fun z => hy ?_
    · rw [show h = 1 from Units.ext (Subsingleton.elim _ _), map_one, map_one]; rfl
    · simpa using LinearMap.congr_fun z (1 : ℂ)
  exact tr (sy (k ρ g)) (k ρ' g')
theorem ex_perm {α : Type} {r r' : ℕ} {a : Fin r → α} {a' : Fin r' → α} (h : ∑ i, ({a i} : Multiset α) = ∑ i, {a' i}) :
    ∃ e : Fin r ≃ Fin r', ∀ i, a' (e i) = a i := by
  classical
  refine ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq ?_, Equiv.ofFiberEquiv_map _⟩
  have := congrArg (Multiset.count c) h
  simp only [AutomorphicComparison.sum_sing, Multiset.count_map] at this
  simp only [Fintype.card_subtype, eq_comm (b := c)]
  exact this
theorem d_cc {e : ℝ} {ω} (g : ρ.Good) (c : IsLocalCentralCharacter ρ ω) : InD ρ e → ∀ z, ‖(ω z : ℂ)‖ = ‖(z : x.K)‖ ^ (Fintype.card ι * e) :=
  fun ⟨δ, h⟩ z => by
  have k := cc_iso (.refl _) (tr (reidx_perm_iso _ _) h) c z
  obtain ⟨y, hy⟩ := @exists_ne _ δ.irr.1 0
  have k : (‖(GeneralLinearGroup.scalar ι z).val.det‖ : ℂ) ^ (e : ℂ) • δ.π (GeneralLinearGroup.scalar ι z) y = (ω z : ℂ) • y :=
    LinearMap.congr_fun k y
  have i := congrArg (fun u => ‖δ.ip u u‖) k
  have n0 : ‖δ.ip y y‖ ≠ 0 := norm_ne_zero_iff.2 fun z => (δ.ip_pos y hy).ne' (by rw [z]; rfl)
  simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, δ.ip_inv, norm_mul, RCLike.norm_conj, ← mul_assoc] at i
  rw [← (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 (mul_right_cancel₀ n0 i), Complex.norm_cpow_real,
    Real.rpow_mul (norm_nonneg _)]
  simp [GeneralLinearGroup.scalar]
def Sp (s : ∀ n, Rp (GLv (Fin n) x.v) → (x.W →* WeilDeligneTheory.Mat n ℂ)) (ρ : Rp (GLv ι x.v)) (a : IrrF x × ℝ) : Prop := IsSegmentWithParameter s (reindexToFin ρ) a
theorem Sp.good (h : Sp s ρ a) : ρ.Good := Lt.good_fin (IsSegmentWithParameter.good h)
theorem Sp.iso (h : Sp s ρ a) (e) (i : IsIsomorphicRep (reidx e ρ) ρ') : Sp s ρ' a := let ⟨f, k⟩ := exists_reindexToFin_iso e i; IsSegmentWithParameter.iso h f k
theorem IsSegmentWithParameter.sp {ρ : Rp (GLv (Fin n) x.v)} (h : IsSegmentWithParameter s ρ a) (e) (i : IsIsomorphicRep (reidx e ρ) ρ') : Sp s ρ' a :=
  h.iso ((Fintype.equivFin ι').symm.trans e) (tr (sy (rx2 e _ _ ρ)) (iso_reidx_of_iso _ i))
def Std (s : ∀ n, Rp (GLv (Fin n) x.v) → (x.W →* WeilDeligneTheory.Mat n ℂ)) (ρ : Rp (GLv (Fin n) x.v)) (φ : WeilDeligneTheory.Par x) : Prop :=
  ∃ (β : Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) (a : Fin β.r → IrrF x × ℝ), (∀ i, Sp s (π i) (a i)) ∧
    (Antitone fun i => (a i).2) ∧ Quo (ParabolicInducedSpace β π 0) ρ ∧ φ = ∑ i, {a i}
def rc (s : ∀ n, Rp (GLv (Fin n) x.v) → (x.W →* WeilDeligneTheory.Mat n ℂ)) : RecFun x := fun _ _ _ ρ => Classical.epsilon (Std s (reindexToFin ρ))
theorem Std.iso {ρ : Rp (GLv (Fin n) x.v)} {ρ' : Rp (GLv (Fin n') x.v)} (h : Std s ρ φ) (e) (i : IsIsomorphicRep (reidx e ρ) ρ') : Std s ρ' φ :=
  transf (fun _ ρ => Std s ρ φ) (fun _ _ _ i ⟨β, π, a, b, c, q, d⟩ => ⟨β, π, a, b, c, quo_iso q i, d⟩) e i h
structure SupercuspidalParamHypotheses (x : Pt) (s : ∀ n, Rp (GLv (Fin n) x.v) → (x.W →* WeilDeligneTheory.Mat n ℂ)) : Prop where
  W : WeilGroupTheorems
  S : IsSch x s
  B : PadicLanglandsClassification
  Z1 : ZelevinskySegmentUniqueQuotient
  Z3 : QuasiSquareIntegrableIffSegment
variable (H : SupercuspidalParamHypotheses x s)
include H
theorem Sp.dim (h : Sp s ρ a) : (locOf x).dim a.1 = Fintype.card ι := IsSegmentWithParameter.dim H.S h
theorem Sp.ne (h : Sp s ρ a) : Nonempty ι := Fintype.card_pos_iff.1 (h.dim H ▸ (H.W.laws x).dim_pos _)
theorem exists_rep_segmentParameter (a : IrrF x × ℝ) (h : (locOf x).dim a.1 = Fintype.card ι) : ∃ ρ : Rp (GLv ι x.v), Sp s ρ a :=
  let ⟨_, k⟩ := sq_ex H.S a h; ⟨_, k.sp (Fintype.equivFin ι) Lc.RIso.refl⟩
theorem Sp.inj (h : Sp s ρ a) (h' : Sp s ρ' a) : ∃ e, IsIsomorphicRep (reidx e ρ) ρ' :=
  let e := Fintype.equivOfCardEq ((h'.dim H).symm.trans (h.dim H))
  ⟨e, back (IsSegmentWithParameter.inj H.S H.Z1 (h.iso e Lc.RIso.refl) h')⟩
theorem Sp.uniq (h : Sp s ρ a) (h' : Sp s ρ a') : a = a' := IsSegmentWithParameter.uniq H.W H.S h h'
theorem Sp.dual (h : Sp s ρ a) (g : ρ₁.Good) (d : IsDual ρ ρ₁) : Sp s ρ₁ (dl1 a) :=
  IsSegmentWithParameter.dual H.W H.S H.Z1 (good_reidx _ g) (isDual_reidx _ d) h
theorem Sp.twC (h : Sp s ρ a) {χ : x.Kˣ →* ℂˣ} (k : Continuous χ) : ∃ a', Sp s (twC ρ (χ.comp GeneralLinearGroup.det)) a' ∧
    tenP (l := locOf x) {a} (parameterOfQuasicharacter x χ) = {a'} :=
  (IsSegmentWithParameter.twC H.W H.S k h).imp fun _ h => ⟨h.1.iso (.refl _) (tr (reidx_perm_iso _ _) (sy (reidx_charTwist_iso ..))), h.2⟩
theorem Sp.cc (h : Sp s ρ a) : CentralCharacterIsDeterminant ρ (chP x {a}) (Fintype.card ι * a.2) :=
  (IsSegmentWithParameter.cc H.W H.S h).iso (Fintype.equivFin ι) (IsSegmentWithParameter.good h) (reidx_reidx_iso _ _ _)
theorem Sp.exp (h : Sp s ρ a) {e} (d : InD ρ e) : a.2 = e := by
  obtain ⟨ω, c⟩ := Lt.exists_isLocalCentralCharacter h.good
  obtain ⟨z, z0, z1⟩ : ∃ z : x.K, 0 < ‖z‖ ∧ ‖z‖ < 1 := NormedField.exists_norm_lt_one _
  have k := ((h.cc H ω c).2 (Units.mk0 z (norm_pos_iff.1 z0))).symm.trans (d_cc h.good c d _)
  have := h.ne H
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ((Real.rpow_right_inj z0 z1.ne).1 k)
theorem Sp.inD (h : Sp s ρ a) : InD ρ a.2 := by
  obtain ⟨m, σ, b, p⟩ := id h
  obtain ⟨e, d⟩ := (H.Z3 x ι ρ (h.ne H) h.good).2 ⟨⟨m, σ, _, p.1⟩, b⟩
  exact h.exp H d ▸ d
theorem exists_segmentParameter_of_inD (ne : Nonempty ι) {e} (d : InD ρ e) : ∃ a, Sp s ρ a ∧ a.2 = e := by
  have g : ρ.Good := let ⟨δ, h⟩ := d; good_iso h (good_tw ⟨δ.smooth, δ.irr⟩ _)
  obtain ⟨Δ, b⟩ := (H.Z3 x ι ρ ne g).1 ⟨e, d⟩
  obtain ⟨c, p⟩ := exists_cuspidalParameter H.S Δ.sc
  have h : Sp s ρ ((c.1, Δ.k), c.2) := ⟨_, _, b, p⟩
  exact ⟨_, h, h.exp H d⟩
section
variable {ρ ρ' : Rp (GLv (Fin n) x.v)}
theorem std_ex (g : ρ.Good) : ∃ φ, Std s ρ φ := by
  rcases n.eq_zero_or_pos with rfl | hn
  · let β : Blocks 0 := ⟨0, id, monotone_id, Function.surjective_id⟩
    obtain ⟨τ, a, q⟩ := Ld.ex_quo (β := β) (π := fun _ => triv _) (z := 0) fun _ => good_triv (x := x)
    exact ⟨_, β, _, Fin.elim0, fun i => i.elim0, fun i => i.elim0, quo_iso q (zero_iso a g), rfl⟩
  obtain ⟨β, d, ⟨e, m, h⟩, q⟩ := H.B.surj x n ρ hn g
  choose a b c using fun i => exists_segmentParameter_of_inD H (ne_B β i) (h i)
  exact ⟨_, β, d, a, b, by simpa only [c] using m, q, rfl⟩
theorem Std.uniq (g : ρ.Good) : Std s ρ φ → Std s ρ φ' → φ = φ' := fun ⟨β, π, a, b, c, q, d⟩ ⟨β', π', a', b', c', q', d'⟩ => by
  rcases n.eq_zero_or_pos with rfl | hn
  · have k : ∀ β : Blocks 0, IsEmpty (Fin β.r) := fun β => ⟨fun i => (β.surj i).choose.elim0⟩
    have := k β; have := k β'; rw [d, d']; simp
  obtain ⟨e, he⟩ := (H.B.inj x n β β' π π' ρ ρ hn ⟨_, c, fun i => (b i).inD H⟩ ⟨_, c', fun i => (b' i).inD H⟩ g g q q').1 Lc.RIso.refl
  rw [d, d', ← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ => let ⟨f, k⟩ := he i; congrArg _ (((b i).iso f k).uniq H (b' _))
theorem Std.inj (g : ρ.Good) (g' : ρ'.Good) : Std s ρ φ → Std s ρ' φ → IsIsomorphicRep ρ ρ' :=
  fun ⟨β, π, a, b, c, q, d⟩ ⟨β', π', a', b', c', q', d'⟩ => by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact zero_iso g g'
  obtain ⟨e, he⟩ := ex_perm (d.symm.trans d')
  exact (H.B.inj x n β β' π π' ρ ρ' hn ⟨_, c, fun i => (b i).inD H⟩ ⟨_, c', fun i => (b' i).inD H⟩ g g' q q').2
    ⟨e, fun i => (b i).inj H (he i ▸ b' _)⟩
end
theorem rc_std (g : ρ.Good) : Std s (reindexToFin ρ) (rc s ι ρ) := Classical.epsilon_spec (std_ex H (good_reidx _ g))
theorem rc_iso (e : ι' ≃ ι) (g : ρ.Good) (i : IsIsomorphicRep (reidx e ρ) ρ') : rc s ι ρ = rc s ι' ρ' :=
  let ⟨f, k⟩ := exists_reindexToFin_iso e i; have g' := good_iso (sy i) (good_reidx e g)
  ((rc_std H g).iso f k).uniq H (good_reidx _ g') (rc_std H g')
theorem Std.eq {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (h : Std s ρ φ) : rc s _ ρ = φ :=
  (rc_std H g).uniq H (good_reidx _ g) (h.iso _ Lc.RIso.refl)
theorem rc_inj (g : ρ.Good) (g' : ρ₁.Good) (e : rc s ι ρ = rc s ι ρ₁) : IsIsomorphicRep ρ ρ₁ :=
  back ((rc_std H g).inj H (good_reidx _ g) (good_reidx _ g') (e ▸ rc_std H g'))
theorem rc_dim (g : ρ.Good) : parameterDim (rc s ι ρ) = Fintype.card ι := by
  obtain ⟨β, π, a, b, -, -, d⟩ := rc_std H g
  rw [d, AutomorphicComparison.sum_sing, parameterDim, Multiset.map_map]
  exact (Finset.sum_congr rfl fun i _ => (b i).dim H).trans (sum_card β)
theorem rc_surj (φ : WeilDeligneTheory.Par x) (h : parameterDim φ = Fintype.card ι) : ∃ ρ, Rp.Good ρ ∧ rc s ι ρ = φ := by
  obtain ⟨β, a, e, c, m⟩ := AutomorphicComparison.exists_blocks φ (fun a => (locOf x).dim a.1) Prod.snd (fun _ _ => (H.W.laws x).dim_pos _) h
  choose π g using fun i => exists_rep_segmentParameter H (a i) (c i).symm
  obtain ⟨ρ, g', q⟩ := Ld.ex_quo (z := 0) fun i => (g i).good
  exact ⟨_, good_reidx (Fintype.equivFin ι) g', (rc_iso H _ g' Lc.RIso.refl).symm.trans (Std.eq H g' ⟨β, π, a, g, m, q, e⟩)⟩
theorem Sp.rc (h : Sp s ρ a) : rc s ι ρ = {a} := by
  have p := Fintype.card_pos_iff.2 (h.ne H)
  exact (rc_iso H _ h.good Lc.RIso.refl).trans (Std.eq H (IsSegmentWithParameter.good h) ⟨Ld.β1 p, _, fun _ => a, fun i => IsSegmentWithParameter.sp h _ Lc.RIso.refl,
    antitone_const, one_quo p (IsSegmentWithParameter.good h), (Fin.sum_univ_one fun _ => ({a} : WeilDeligneTheory.Par x)).symm⟩)
theorem segmentParameter_of_rc_eq_singleton (g : ρ.Good) (e : rc s ι ρ = {a}) : Sp s ρ a := by
  obtain ⟨τ, h⟩ := exists_rep_segmentParameter H (ι := ι) a (by simpa [e, parameterDim] using rc_dim H g)
  exact h.iso (.refl _) (tr (reidx_perm_iso _ _) (rc_inj H h.good g ((h.rc H).trans e.symm)))
end AutomorphicRepresentationsGL.ZelevinskyClassification
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.ZelevinskyClassification
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open CM (good_iso)
open LocalHarmonicAnalysis.BernsteinZelevinskyTheory (dl1 du0 sum_card)
variable {x : Pt} {n n' m m' : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {s : ∀ n, Rp (GLv (Fin n) x.v) → (x.W →* WeilDeligneTheory.Mat n ℂ)} {ρ ρ₁ : Rp (GLv ι x.v)} {ρ' : Rp (GLv ι' x.v)} {a a' : IrrF x × ℝ}
  {φ φ' : WeilDeligneTheory.Par x} (H : SupercuspidalParamHypotheses x s)
include H
theorem rc_fin (g : ρ.Good) : rc s _ (reindexToFin ρ) = rc s ι ρ := (rc_iso H _ g Lc.RIso.refl).symm
theorem rc_eq_of_iso (g : ρ.Good) (i : IsIsomorphicRep ρ ρ₁) : rc s ι ρ = rc s ι ρ₁ := rc_iso H (.refl _) g (tr (reidx_perm_iso _ _) i)
theorem rc_tw (g : ρ.Good) {χ : x.Kˣ →* ℂˣ} (k : Continuous χ) :
    rc s ι (twC ρ (χ.comp GeneralLinearGroup.det)) = tenP (rc s ι ρ) (parameterOfQuasicharacter x χ) := by
  obtain ⟨β, π, a, b, c, q, d⟩ := rc_std H g
  choose a' b' e using fun i => (b i).twC H k
  obtain ⟨u, t, hu⟩ := exists_parQ_eq_singleton H.W k
  have : ∀ i, (a' i).2 = (a i).2 + t := fun i => by
    have : a' i ∈ tenP (l := locOf x) {a i} (parameterOfQuasicharacter x χ) := by rw [e]; exact Multiset.mem_singleton_self _
    rw [hu] at this
    simp only [tenP, Multiset.singleton_bind, Multiset.mem_map] at this
    obtain ⟨_, -, h⟩ := this
    rw [← h]
  rw [d, Ld.tenP_sum_left₂, ← rc_fin H (good_charTwist g k), reindexToFin, rc_eq_of_iso H (good_reidx _ (good_charTwist g k)) (reidx_charTwist_iso ..)]
  exact Std.eq H (good_charTwist (good_reidx _ g) k) ⟨β, _, a', b', fun i j l => by simpa only [this, add_le_add_iff_right] using c l,
    quotient_induced_charTwist k (fun _ => Lc.RIso.refl) q, Finset.sum_congr rfl fun i _ => e i⟩
theorem rc_tw_eq_shift (g : ρ.Good) (t : ℝ) : rc s ι (ρ.tw t) = shift t (rc s ι ρ) :=
  LocalHarmonicAnalysis.BernsteinZelevinskyTheory.parameter_unramifiedTwist_eq_shift H.W (fun _ _ _ _ _ g k => rc_tw H g k) _ _ _ g
theorem rc_cc (g : ρ.Good) {ω} (c : IsLocalCentralCharacter ρ ω) {σ : x.W →* WeilDeligneTheory.Mat n ℂ} (e : ch σ = chP x (rc s ι ρ)) (w) :
    (σ w).det = ω (weilReciprocityMap x w) := by
  obtain ⟨β, π, a, b, -, q, d⟩ := rc_std H g
  have := (CentralCharacterIsDeterminant.quo (fun i => (b i).good) (good_reidx _ g) q (fun i => (b i).cc H) ω (cc_iso _ Lc.RIso.refl c)).1
  rw [show ∑ i, chP x {a i} = ch σ by rw [e, d, AutomorphicComparison.sum_sing, chP, Multiset.map_map]; simp [chP, List.sum_ofFn]] at this
  exact congrFun ((dt_character_det σ).uniq this) w
theorem Pc.rc {σ : Rp (GLv (Fin m) x.v)} {c} (p : Pc s σ c) : rc s _ σ = {((c.1, 0), c.2)} :=
  (IsSegmentWithParameter.sp (a := ((c.1, 0), c.2)) ⟨_, _, seg_self p.1, p⟩ (.refl _) (reidx_perm_iso _ _)).rc H
theorem cuspidalParameter_of_rc_eq_singleton (g : ρ.Good) {b t} (e : rc s ι ρ = {((b, 0), t)}) : Pc s (reindexToFin ρ) (b, t) := by
  obtain ⟨m, σ, p⟩ := cuspidalParameter_surjective H.S (b, t)
  obtain ⟨f, k⟩ := (segmentParameter_of_rc_eq_singleton H p.1.2.1 (p.rc H)).inj H (segmentParameter_of_rc_eq_singleton H g e)
  exact p.iso H.S (((Fintype.equivFin ι).symm).trans f) (tr (sy (rx2 f _ _ σ)) (iso_reidx_of_iso _ k))
theorem rc_sc [LinearOrder ι] (ne : Nonempty ι) (g : ρ.Good) : SCusp ρ ↔ ∃ a t, rc s ι ρ = {((a, 0), t)} :=
  ⟨fun h => let ⟨c, p⟩ := exists_cuspidalParameter H.S (σ := reindexToFin ρ) ⟨Fintype.card_pos, good_reidx _ g, supercuspidal_reidx _ h⟩
    ⟨c.1, c.2, (rc_fin H g).symm.trans (p.rc H)⟩,
   fun ⟨_, _, e⟩ => sc_iso (reidx_reidx_iso _ (Fintype.equivFin ι) ρ) (supercuspidal_reidx _ (cuspidalParameter_of_rc_eq_singleton H g e).1.2.2)⟩
theorem rc_gl_one_charTwist {χ : x.Kˣ →* ℂˣ} (k : Continuous χ) : rc s (Fin 1) (twC (triv _) (χ.comp GeneralLinearGroup.det)) = parameterOfQuasicharacter x χ := by
  have h : SC (twC (triv (GLv (Fin 1) x.v)) (χ.comp GeneralLinearGroup.det)) :=
    ⟨one_pos, good_charTwist good_triv k, fun c ⟨b, hb⟩ => absurd (Subsingleton.elim c b) hb.ne⟩
  obtain ⟨c, p⟩ := exists_cuspidalParameter H.S h
  have e : chQ x χ = c.1.1 * WeilDeligneTheory.nrm x.k x.P c.2 := p.2 ▸ congrArg subgroupExtendByZero₃ (funext fun w => by
    rw [← H.S.cc _ _ χ h (fun z => congrArg (fun u => (χ u : ℂ) • (1 : Module.End ℂ ℂ))
      (Units.ext (by simp [GeneralLinearGroup.scalar]) : GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 1) z) = z)) w,
      det_fin_one, trace_fin_one])
  exact (p.rc H).trans (Z_inj weil x (funext fun t => funext fun g => by
    rw [Z1, symPowTrace_zero, mul_one, ← e]; exact (invariant_parameterOfCharacter weil x (isWeilCharacter_iff.1 ((H.W.rc.ch1 x _).2 ⟨χ, k, rfl⟩)) t g).symm))
theorem rc_pair {σ : Rp (GLv (Fin n) x.v)} {σ' : Rp (GLv (Fin m) x.v)} (h : SC σ) (h' : SC σ') :
    parameterOfCharacter x (ch (s _ σ) * ch (s _ σ')) = tenP (rc s _ σ) (rc s _ σ') := by
  obtain ⟨c, p⟩ := exists_cuspidalParameter H.S h; obtain ⟨c', p'⟩ := exists_cuspidalParameter H.S h'
  rw [p.par H.S p', p.rc H, p'.rc H]
variable {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {τ : Rp (GLv (Fin n) x.v)}
theorem rc_seg {b t} (hn : 0 < n) (h : ∀ i, (π i).Good ∧ rc s _ (π i) = {((b, 0), t)}) (g : τ.Good)
    (q : Quo (ParabolicInducedSpace β π fun i => -rhoB β.r i) τ) : rc s _ τ = {((b, β.r - 1), t)} := by
  obtain ⟨m, σ, p⟩ := cuspidalParameter_surjective H.S (b, t)
  choose f k using fun i => (segmentParameter_of_rc_eq_singleton H p.1.2.1 (p.rc H)).inj H (segmentParameter_of_rc_eq_singleton H (h i).1 (h i).2)
  have := (β.blk ⟨0, hn⟩).pos
  exact (IsSegmentWithParameter.sp (a := ((b, β.r - 1), t)) ⟨m, σ, ⟨p.1, g, β, _, by show _ = β.r - 1 + 1; omega, fun i => ⟨f i, rfl⟩,
    quo_congr (fun i => sy (k i)) q⟩, p⟩ (.refl _) (reidx_perm_iso _ _)).rc H
theorem rc_langlands_quotient_eq_sum {a : Fin β.r → IrrF x × ℝ} (h : ∀ i, Sp s (π i) (a i)) (m : Antitone fun i => (a i).2) (g : τ.Good)
    (q : Quo (ParabolicInducedSpace β π 0) τ) : rc s _ τ = ∑ i, {a i} := Std.eq H g ⟨β, π, a, h, m, q, rfl⟩
theorem rc_langlands_subrep_eq_sum {a : Fin β.r → IrrF x × ℝ} (h : ∀ i, Sp s (π i) (a i)) (m : Monotone fun i => (a i).2) (g : τ.Good)
    (q : Emb (ParabolicInducedSpace β π 0) τ) : rc s _ τ = ∑ i, {a i} := by
  have h' : ∀ k : Fin (rv β).r, Sp s (reidx (rf β k) (π _)) (a (Fin.revPerm.symm k)) := fun k => (h _).iso _ Lc.RIso.refl
  have m' : Antitone fun k : Fin (rv β).r => (a (Fin.revPerm.symm k)).2 := fun i j l => m (Fin.rev_le_rev.2 l)
  obtain ⟨ρ, g', q'⟩ := Ld.ex_quo (β := rv β) (z := 0) fun k => (h' k).good
  have i : IsIsomorphicRep ρ τ := by
    rcases n.eq_zero_or_pos with rfl | hn
    · exact zero_iso g' g
    exact H.B.sub x n (rv β) β _ π Fin.revPerm.symm ρ τ hn ⟨_, m', fun k => (h' k).inD H⟩
      (fun k => ⟨(rf β k).symm, reidx_reidx_iso _ _ _⟩) (fun k => by
        have : k.1 < β.r := k.2
        show β.r - (k.1 + 1) + k.1 + 1 = β.r
        omega) g' g q' q
  rw [← rc_eq_of_iso H g' i, rc_langlands_quotient_eq_sum H h' m' g' q']
  exact (Fin.revPerm.symm).sum_comp fun k => ({a k} : WeilDeligneTheory.Par x)
omit H in
theorem dual_sum {r} (a : Fin r → IrrF x × ℝ) : dualP (l := locOf x) (∑ i, {a i}) = ∑ i, {dl1 (a i)} := by
  rw [AutomorphicComparison.sum_sing, AutomorphicComparison.sum_sing]; exact Multiset.map_map ..
theorem rc_dual (g : ρ.Good) (g' : ρ₁.Good) (d : IsDual ρ ρ₁) : rc s ι ρ₁ = dualP (rc s ι ρ) := by
  obtain ⟨β, π, a, b, c, q, e⟩ := rc_std H g
  choose π' g1 d1 using fun i => exists_dual (b i).good
  obtain ⟨τ, g2, d2, q2⟩ := quo_dual (fun i => (b i).good) g1 d1 (good_reidx _ g) q
  rw [e, dual_sum, ← rc_langlands_subrep_eq_sum H (fun i => (b i).dual H (g1 i) (d1 i)) (fun i j l => neg_le_neg (c l)) g2 q2, ← rc_fin H g']
  exact rc_eq_of_iso H (good_reidx _ g') (dual_uniq (good_reidx _ g) (good_reidx _ g') g2 (isDual_reidx _ d) d2)
end AutomorphicRepresentationsGL.ZelevinskyClassification
end
end
