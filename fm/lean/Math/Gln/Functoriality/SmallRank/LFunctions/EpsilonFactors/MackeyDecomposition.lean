import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.RelationTheorem
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.InductionMackey
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.Conductors
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdelicExistence
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.StandardAdditiveCharacter
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.LambdaProduct
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Finset
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ClassFieldsTheory.D
variable {k L : Fld} [NumberField k] [NumberField L]
def th {H : Subgroup G} (χ : H →* ℂˣ) : G → ℂ := subgroupExtendByZero₃ fun g => (χ g : ℂ)
def HasFiniteLevel₄ {H : Subgroup G} (χ : H →* ℂˣ) : Prop :=
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : H, (g : G) ∈ Gal N → χ g = 1
lemma th_mem {H : Subgroup G} (χ : H →* ℂˣ) {g} (h : g ∈ H) : th χ g = χ ⟨g, h⟩ := subgroupExtendByZero_of_mem₂ _ h
lemma th_not {H : Subgroup G} (χ : H →* ℂˣ) {g} (h : g ∉ H) : th χ g = 0 := subgroupExtendByZero_of_not_mem _ h
lemma th_conj {H : Subgroup G} (χ : H →* ℂˣ) {u} (hu : u ∈ H) (g) : th χ (u⁻¹ * g * u) = th χ g := by
  by_cases hg : g ∈ H
  · rw [th_mem χ hg, th_mem χ (mul_mem (mul_mem (inv_mem hu) hg) hu),
      show (⟨u⁻¹ * g * u, _⟩ : H) = (⟨u, hu⟩ : H)⁻¹ * ⟨g, hg⟩ * ⟨u, hu⟩ from rfl, map_mul, map_mul,
      mul_right_comm]; simp
  · rw [th_not χ hg, th_not χ fun h => hg (by simpa [mul_assoc] using mul_mem (mul_mem hu h) (inv_mem hu))]
lemma ind_th {S U : Subgroup G} (χ : U →* ℂˣ) {T} [Fintype T] {r : T → G} (h : Reps S U r) {g} (hg : g ∈ S) :
    induceCharacter S U (th χ) g = ∑ t, th χ ((r t)⁻¹ * g * r t) := induceCharacter_eq_sum h _ (fun _ _ hu g => th_conj χ hu g) hg
lemma ind_one {S U : Subgroup G} (χ : U →* ℂˣ) [hf : (U.subgroupOf S).FiniteIndex] :
    induceCharacter S U (th χ) 1 = U.relIndex S := by
  obtain ⟨T, _, r, h⟩ := exists_reps S U hf
  simp [ind_th χ h (one_mem _), th_mem χ (one_mem _), ← h.card, show (⟨1, one_mem U⟩ : U) = 1 from rfl]
lemma ind_char {S U : Subgroup G} (χ : U →* ℂˣ) (χ' : U.subgroupOf S →* ℂˣ)
    (e : ∀ (g : U.subgroupOf S) (g' : U), ((g : S) : G) = g' → χ' g = χ g') (g : S) :
    induceCharacter S U (th χ) g = SymmetricPowerDeduction.indChar _ χ' g := by
  rw [induceCharacter, subgroupExtendByZero_coe]
  refine finsum_congr fun x => ?_
  split_ifs with h
  · exact (th_mem χ h).trans (congrArg _ (e _ ⟨_, h⟩ rfl).symm)
  · exact th_not χ h
lemma HasFiniteLevel₄.open {H : Subgroup G} {χ : H →* ℂˣ} (h : HasFiniteLevel₄ χ) : IsOpen (χ.ker : Set H) := by
  obtain ⟨N, _, h⟩ := h
  exact Subgroup.isOpen_mono (H₁ := (Gal N).subgroupOf H) h ((isOpen_Gal N).preimage continuous_subtype_val)
lemma HasFiniteLevel₄.cont {H : Subgroup G} {χ : H →* ℂˣ} (h : HasFiniteLevel₄ χ) : Continuous χ :=
  cont_of_ker χ (h.open.mem_nhds (one_mem _)) fun _ h => h
lemma HasFiniteLevel₄.mul {H : Subgroup G} {χ χ' : H →* ℂˣ} (h : HasFiniteLevel₄ χ) (h' : HasFiniteLevel₄ χ') : HasFiniteLevel₄ (χ * χ') := by
  obtain ⟨N, a, h⟩ := h
  obtain ⟨N', a', h'⟩ := h'
  obtain ⟨M, b, -, c, d⟩ := exists_normal_gal_le_gal a a'
  exact ⟨M, b, fun g hg => by simp [h g (c hg), h' g (d hg)]⟩
lemma HasFiniteLevel₄.inv {H : Subgroup G} {χ : H →* ℂˣ} (h : HasFiniteLevel₄ χ) : HasFiniteLevel₄ χ⁻¹ :=
  h.imp fun _ h => ⟨h.1, fun g hg => by simp [h.2 g hg]⟩
lemma HasFiniteLevel₄.res {H H' : Subgroup G} {χ : H →* ℂˣ} (h : HasFiniteLevel₄ χ) (l : H' ≤ H) : HasFiniteLevel₄ (χ.comp (Subgroup.inclusion l)) :=
  h.imp fun _ h => ⟨h.1, fun _ hg => h.2 _ hg⟩
lemma isOpenKernelHeckeCharacter_hecke₂ (hc : CFT) {A : Type} [CommGroup A] {χ : Gal k →* A} (h2 : IsOpen (χ.ker : Set (Gal k))) :
    IsOpenKernelHeckeCharacter₃ (hecke k χ) := by
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have h3 : Continuous χ := cont_of_ker χ (h2.mem_nhds (one_mem _)) fun _ h => h
  obtain ⟨a, b, -⟩ := (hecke' hc weil).spec k A χ h3
  exact ⟨(isOpen_discrete {1}).preimage a, b⟩
lemma HasFiniteLevel₄.hk (hc : CFT) {χ : Gal k →* ℂˣ} (h : HasFiniteLevel₄ χ) : IsOpenKernelHeckeCharacter₃ (hecke k χ) := isOpenKernelHeckeCharacter_hecke₂ hc h.open
lemma hecke_mul {χ χ' : Gal k →* ℂˣ} (h : HasFiniteLevel₄ χ) (h' : HasFiniteLevel₄ χ') : hecke k (χ * χ') = hecke k χ * hecke k χ' :=
  hecke_eq fun a g e => by simp [hecke_spec h.cont a g e, hecke_spec h'.cont a g e, mul_comm]
lemma hecke_inv {χ : Gal k →* ℂˣ} (h : HasFiniteLevel₄ χ) : hecke k χ⁻¹ = (hecke k χ)⁻¹ :=
  hecke_eq fun a g e => by simp [hecke_spec h.cont a g e]
lemma weilGroup_le_galoisGroup₂ (x : Pt) : x.W ≤ Gal x.k := fun _ h => ((weil.le x).2 h).2
def lc (x : Pt) (χ : Gal x.k →* ℂˣ) : x.Kˣ →* ℂˣ := (hecke x.k χ).comp (atI x.v)
lemma lc_rec (hc : CFT) (x : Pt) {χ : Gal x.k →* ℂˣ} (h : HasFiniteLevel₄ χ) (w : x.W) :
    lc x χ (weilReciprocityMap x w) = χ ⟨w, weilGroup_le_galoisGroup₂ x w.2⟩ := hecke_loc hc h.cont x.v x.P x.max x.ov w _ _ rfl (isLocalIdeleAtFinitePlace_localIdele _ _)
lemma lc_cont (hc : CFT) (x : Pt) {χ : Gal x.k →* ℂˣ} (h : HasFiniteLevel₄ χ) : Continuous (lc x χ) := by
  obtain ⟨N, _, hN⟩ := id h
  obtain ⟨η, ⟨s, hs, a⟩, b⟩ := fac_rec hc (χ.comp (Subgroup.inclusion (weilGroup_le_galoisGroup₂ x))) N fun g _ hg => hN _ hg
  refine cont_of_ker _ hs fun z hz => ?_
  obtain ⟨w, rfl⟩ := rec_surj hc x z
  rw [lc_rec hc x h]; exact (b w).symm.trans (a _ hz)
lemma lc_unr (hc : CFT) (x : Pt) {χ : Gal x.k →* ℂˣ} (h : HasFiniteLevel₄ χ) :
    UnrAt (hecke x.k χ) x.v ↔ ∀ g : Gal x.k, (g : G) ∈ LocalInertiaGroup x.k x.P → χ g = 1 := by
  refine ⟨fun H g hg => (lc_rec hc x h ⟨g, localInertiaGroup_le_weilGroup hg⟩).symm.trans (H _ ?_), fun H u hu => ?_⟩
  · rw [mem_completionUnits_iff_ord, ord_weilReciprocityMap hc, deg_eq_zero_of_mem_localInertiaGroup hg, neg_zero]
  · obtain ⟨w, rfl⟩ := rec_surj hc x u
    exact (lc_rec hc x h w).trans (H _ ((deg_eq_zero w.2).1 (neg_eq_zero.1 ((ord_weilReciprocityMap hc x w).symm.trans hu))))
lemma unr_val {A : Type} [CommGroup A] {K : Type} [Field K] [NumberField K] {v : Pl K} {η : (FinitePlaceCompletion v)ˣ →* A}
    (h : ∀ u ∈ CompletionUnits v, η u = 1) {π} (hπ : od π = 1) (a) : η a = η π ^ od a := by
  have := h _ (split hπ a)
  rwa [map_mul, map_zpow, zpow_neg, mul_inv_eq_one] at this
lemma phi_W (x : Pt) : Phi x.k x.P ∈ x.W := (weil.phi x).1
lemma order_localReciprocity_frobenius (hc : CFT) (x : Pt) : od (weilReciprocityMap x ⟨_, phi_W x⟩) = 1 := by
  rw [ord_weilReciprocityMap hc]; exact neg_eq_iff_eq_neg.2 (weil.phi x).2.1
lemma isB_th (x : Pt) {χ : Gal x.k →* ℂˣ} (h : HasFiniteLevel₄ χ) :
    IsSmoothCharacterBounded True x.k x.P 1 (th (χ.comp (Subgroup.inclusion (weilGroup_le_galoisGroup₂ x)))) := by
  obtain ⟨N, fd, h⟩ := h
  let ψ : x.W →* ℂ := (Units.coeHom ℂ).comp (χ.comp (Subgroup.inclusion (weilGroup_le_galoisGroup₂ x)))
  have h1 : ∀ g : x.W, (g : G) ∈ Gal N → twR ψ (1 : x.W →* Mat 1 ℂ) g = 1 := fun g hg => by
    simp [twistRep_apply₅, show ψ g = 1 from congrArg Units.val (h ⟨g, _⟩ hg)]
  have := gal_fi fd
  refine ⟨twR ψ 1, ⟨N, fd, fun g _ => h1 g⟩, fun _ => bdd_fin ((Gal N).subgroupOf _) h1, ?_⟩
  unfold ch th; congr 1; funext g; simp [twistRep_apply₅, ψ]
def irr (x : Pt) {χ : Gal x.k →* ℂˣ} (h : HasFiniteLevel₄ χ) : BoundedIrreducibleWeilCharacter x.k x.P := ⟨_, (isB_th x h).isIrr⟩
lemma irr_unr (hc : CFT) (x : Pt) {χ : Gal x.k →* ℂˣ} (h : HasFiniteLevel₄ χ) : IsUnramifiedIrreducible (irr x h) ↔ UnrAt (hecke x.k χ) x.v := by
  rw [lc_unr hc x h]
  exact ⟨fun H g hg => Units.ext ((th_mem _ (localInertiaGroup_le_weilGroup hg)).symm.trans (H g hg)),
    fun H g hg => (th_mem _ (localInertiaGroup_le_weilGroup hg)).trans (congrArg Units.val (H ⟨g, hg.2⟩ hg))⟩
lemma irr_phi (hc' : CFT) (x : Pt) {χ : Gal x.k →* ℂˣ} (h : HasFiniteLevel₄ χ) (u : UnrAt (hecke x.k χ) x.v) :
    (irr x h).1 (Phi x.k x.P) = hc (hecke x.k χ) x.v := by
  rw [hc, if_pos u]
  refine (th_mem _ (phi_W x)).trans (congrArg Units.val ((lc_rec hc' x h ⟨_, phi_W x⟩).symm.trans ?_))
  rw [unr_val (η := lc x χ) u (ex_pi x.v).choose_spec, order_localReciprocity_frobenius hc', zpow_one]; rfl

variable (h : k ≤ L)
lemma under_prime_eq_of_mem_placesOver {v w} (hw : w ∈ placesOver₅ h v) : (ptV L w).P.under (𝓞 k) = v.asIdeal := by
  rw [← (mem_plOver h v).1 hw, ← show (ptV L w).P.under (𝓞 L) = w.asIdeal from (ptV L w).ov]; rfl
lemma liesOver_points_of_mem_placesOver {v w} (hw : w ∈ placesOver₅ h v) : WeilDeligneTheory.Ov (ptV k v) (ptV L w) (mv (ptV k v) (ptV L w)) :=
  have := weil.mv (ptV k v) (ptV L w) h (under_prime_eq_of_mem_placesOver h hw); ⟨h, this.1, this.2⟩
lemma ex_V (L : Fld) [NumberField L] {Q : Ideal Zb} (hQ : Q.IsMaximal) :
    ∃ w, ∃ u ∈ Gal L, Q = u • (ptV L w).P :=
  ⟨(ptP L inferInstance Q hQ).v, trans_primes L _ _ (ptV L _).ov⟩
lemma V_inj {w w' : Pl L} {u} (hu : u ∈ Gal L) (e : (ptV L w').P = u • (ptV L w).P) : w = w' :=
  HeightOneSpectrum.ext ((ptV L w).ov.symm.trans ((Same.under ⟨u, hu, e⟩).trans (ptV L w').ov))
lemma mem_over {v w} (e : (ptV L w).P.under (𝓞 k) = v.asIdeal) : w ∈ placesOver₅ h v :=
  mem_placesOverHom.2 (F.liesOver_inclusion_of_le (x := mvP (ptV k v) _ (ptV L w).max e) (y := ptV L w) ⟨h, rfl⟩)
lemma mackey (v : Pl k) : ∃ (S : placesOver₅ h v → Type) (_ : ∀ w, Fintype (S w)) (ρ : ∀ w, S w → G),
    (∀ w, Reps (WW k (ptV L w.1).P) (ptV L w.1).W (ρ w)) ∧
    Reps (Gal k) (Gal L) fun p : Σ w, S w => (mv (ptV k v) (ptV L p.1.1))⁻¹ * ρ p.1 p.2 := by
  have o := fun w : placesOver₅ h v => liesOver_points_of_mem_placesOver h w.2
  choose S i ρ hρ using fun w => (o w).reps weil
  refine ⟨S, i, ρ, hρ, ?_⟩
  have hD : ∀ w τ, ρ w τ • (ptV L w.1).P = (ptV L w.1).P := fun w τ =>
    mem_Dec.1 ((weil.le (o w).mid).2 ((hρ w).mem τ)).1
  have e1 : ∀ (w : placesOver₅ h v) τ, (ptV L w.1).P = ((mv (ptV k v) (ptV L w.1))⁻¹ * ρ w τ)⁻¹ • (ptV k v).P :=
    fun w τ => by rw [mul_inv_rev, inv_inv, mul_smul, ← (o w).eq, eq_inv_smul_iff, hD]
  refine ⟨fun p => (Gal k).mul_mem (inv_mem (o p.1).mem) ((weil.le (o p.1).mid).2 ((hρ p.1).mem _)).2,
    fun γ hγ => ?_, ?_⟩
  · obtain ⟨w, u, hu, e⟩ := ex_V L (max_smul γ⁻¹ (ptV k v).max)
    have hw : w ∈ placesOver₅ h v := mem_over h ((Same.under ⟨γ * u, mul_mem hγ (Gal_anti h hu), by
          rw [mul_smul, ← e, smul_inv_smul]⟩).trans (ptV k v).ov)
    have o' := o ⟨w, hw⟩
    obtain ⟨ω, h1, h2⟩ := weil.dense o'.mid L inferInstance (mv (ptV k v) (ptV L w) * γ * u)
      ⟨mem_Dec.2 (by
        show _ • (ptV L w).P = (ptV L w).P
        rw [mul_smul, ← e, mul_smul, smul_inv_smul]; exact o'.eq.symm),
      (Gal k).mul_mem (mul_mem o'.mem hγ) (Gal_anti h hu)⟩
    obtain ⟨τ, hτ⟩ := (hρ ⟨w, hw⟩).ex ω h1
    refine ⟨⟨⟨w, hw⟩, τ⟩, ?_⟩
    have := (Gal L).mul_mem ((Gal L).mul_mem ((weil.le _).2 hτ).2 h2) (inv_mem hu)
    simpa [mul_assoc] using this
  · rintro ⟨w, τ⟩ ⟨w', τ'⟩ x
    obtain rfl : w' = w := Subtype.ext (V_inj x (by
      rw [mul_smul, eq_comm, ← eq_inv_smul_iff, inv_inv, e1 w' τ', smul_inv_smul, e1 w τ, smul_inv_smul]))
    congr 1
    refine (hρ w').inj _ _ ?_
    rw [(o w').eqW weil]
    exact ⟨Subgroup.mul_mem _ (inv_mem ((hρ w').mem _)) ((hρ w').mem _),
      show _ ∈ Gal L by simpa [mul_assoc] using x⟩
lemma idx_sum (v : Pl k) :
    ∑ w ∈ placesOver₅ h v, (ptV L w).W.relIndex (WW k (ptV L w).P) = (Gal L).relIndex (Gal k) := by
  obtain ⟨S, _, ρ, a, b⟩ := mackey h v
  rw [← b.card, Fintype.card_sigma, ← sum_coe_sort]
  exact sum_congr rfl fun w _ => (a w).card.symm
def pc (v : Pl k) (w : Pl L) {χ : Gal L →* ℂˣ} (hχ : HasFiniteLevel₄ χ) : G → ℂ :=
  restrictConjCharacter (ptV k v).W (mv (ptV k v) (ptV L w))⁻¹ (induceCharacter (WW k (ptV L w).P) (ptV L w).W (irr (ptV L w) hχ).1)
include h in
lemma mackey_ind (v : Pl k) {χ : Gal L →* ℂˣ} (hχ : HasFiniteLevel₄ χ) {g} (hg : g ∈ (ptV k v).W) :
    induceCharacter (Gal k) (Gal L) (th χ) g = ∑ w ∈ placesOver₅ h v, pc v w hχ g := by
  obtain ⟨S, _, ρ, a, b⟩ := mackey h v
  rw [ind_th χ b (weilGroup_le_galoisGroup₂ (ptV k v) hg), Fintype.sum_sigma, ← sum_coe_sort (placesOver₅ h v)]
  refine sum_congr rfl fun w _ => ?_
  have o := liesOver_points_of_mem_placesOver h w.2
  refine Eq.trans (sum_congr rfl fun τ _ => ?_) (o.ind_eq weil (a w) (isB_th (ptV L w.1) hχ) g).symm
  have hu := (weil.le (ptV k v)).2 ((o.memW weil).1 ((a w).mem τ))
  have k1 : ((mv (ptV k v) (ptV L w.1))⁻¹ * ρ w τ)⁻¹ * g * ((mv (ptV k v) (ptV L w.1))⁻¹ * ρ w τ) ∈
      WW k (ptV L w.1).P := (o.memW weil).2 (by simpa [mul_assoc] using (conj_D weil hu g).1.2 hg)
  generalize _ * g * _ = z at k1
  by_cases hz : z ∈ Gal L
  · rw [th_mem χ hz, th_mem _ ((o.eqW weil).ge ⟨k1, hz⟩)]; rfl
  · rw [th_not χ hz, th_not _ fun e => hz (weilGroup_le_galoisGroup₂ _ e)]
def ff (w : Pl L) : ℕ := (exists_residueCard_eq_pow₃ h (ptV L w).P).choose
lemma residueDegree_pos₃ (w) : 0 < ff h w := (exists_residueCard_eq_pow₃ h (ptV L w).P).choose_spec.1
lemma residueCard_eq_pow_residueDegree₃ (w) : (ptV L w).q = GaloisComparison.qq k (ptV L w).P ^ ff h w := (exists_residueCard_eq_pow₃ h (ptV L w).P).choose_spec.2
lemma absNorm_eq_absNorm_pow_ff {v w} (hw : w ∈ placesOver₅ h v) : Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ ff h w :=
  (weil.phi (ptV L w)).2.2.2.symm.trans ((residueCard_eq_pow_residueDegree₃ h w).trans
    (congrArg (· ^ _) ((liesOver_points_of_mem_placesOver h hw).q.trans (weil.phi (ptV k v)).2.2.2)))
def UnramifiedPowerSum (x : Pt) (θ : G → ℂ) (n : ℕ) : ℂ :=
  ((((boundedConstituents x.k x.P θ).filter IsUnramifiedIrreducible).map fun c => c.1 (Phi x.k x.P)).map (· ^ n)).sum
lemma unramifiedPowerSum_mackeyComponent (hc' : CFT) {v w} (hw : w ∈ placesOver₅ h v) {χ : Gal L →* ℂˣ} (hχ : HasFiniteLevel₄ χ) (n) :
    UnramifiedPowerSum (ptV k v) (pc v w hχ) n = if UnrAt (hecke L χ) w ∧ ff h w ∣ n then
      ff h w * hc (hecke L χ) w ^ (n / ff h w) else 0 := by
  refine (unr_pow weil (liesOver_points_of_mem_placesOver h hw) (residueDegree_pos₃ h w) (fun g hg => deg_sub h (residueCard_eq_pow_residueDegree₃ h w) hg)
    (relIndex_weilGroup_eq_relIndex_inertia_mul h (residueDegree_pos₃ h w) (residueCard_eq_pow_residueDegree₃ h w)) (irr (ptV L w) hχ) n).trans ?_
  rw [irr_unr hc']
  split_ifs with e e' e'
  · rw [irr_phi hc' _ _ e.1]; rfl
  · exact (e' e).elim
  · exact (e e').elim
  · rfl
lemma mackeyComponent_frobenius_pow (hc' : CFT) {v w} (hw : w ∈ placesOver₅ h v) {χ : Gal L →* ℂˣ} (hχ : HasFiniteLevel₄ χ) (u : UnrAt (hecke L χ) w)
    (e : LocalInertiaGroup k (ptV L w).P ≤ Gal L) (n : ℕ) : pc v w hχ (Phi k (ptV k v).P ^ n) = UnramifiedPowerSum (ptV k v) (pc v w hχ) n := by
  have o := liesOver_points_of_mem_placesOver h hw
  have a := (induceIndecomposable_unramified weil o (residueDegree_pos₃ h w) (fun g hg => deg_sub h (residueCard_eq_pow_residueDegree₃ h w) hg)
    (relIndex_weilGroup_eq_relIndex_inertia_mul h (residueDegree_pos₃ h w) (residueCard_eq_pow_residueDegree₃ h w)) (Subgroup.relIndex_eq_one.2 fun g hg => ⟨hg.1, e hg⟩)
    (irr (ptV L w) hχ, 0) ⟨rfl, (irr_unr hc' _ hχ).2 u⟩).1
  have b : ∀ c ∈ boundedConstituents (ptV k v).k (ptV k v).P (pc v w hχ), IsUnramifiedIrreducible c := fun c hc => (a (c, 0) (Multiset.mem_map_of_mem _ hc)).2
  have e0 := (o.ind weil (isB_th (ptV L w) hχ)).sum_boundedConstituents
  rw [UnramifiedPowerSum, Multiset.filter_eq_self.2 b, Multiset.map_map]
  refine (congrFun e0 _).symm.trans ((multiset_map_sum_apply₃ ..).trans (congrArg _ (Multiset.map_congr rfl fun c hc => ?_)))
  refine ((b c hc).val weil (ptV k v) (pow_mem (phi_W _) n)).trans ?_
  rw [← zpow_natCast, weil_deg_zpow₃ weil _ (phi_W _),
    (weil.phi _).2.1]
  simp
lemma sum_mul_UU_eq_zero_of_sum_eq_zero (x : Pt) {J : Type} [Fintype J] (m : J → ℤ) {θ : J → G → ℂ} (hθ : ∀ j, ∃ n, IsSmoothCharacterBounded True x.k x.P n (θ j))
    (e : ∀ g, ∑ j, (m j : ℂ) * θ j g = 0) (n) : ∑ j, (m j : ℂ) * UnramifiedPowerSum x (θ j) n = 0 := by
  have k : ∀ a : J → ℕ, ((∑ j, a j • boundedConstituents x.k x.P (θ j)).map fun a => a.1).sum = fun g => ∑ j, a j • θ j g :=
    fun a => by
      rw [P.multiset_map_finset_sum₂₅, Multiset.sum_sum]; funext g
      simp [Multiset.map_nsmul, Multiset.sum_nsmul, fun j => (hθ j).choose_spec.sum_boundedConstituents]
  have := multiset_map_sum_injective (linearIndependent_irreducible_characters weil x) ((k fun j => (m j).toNat).trans
    ((funext fun g => sum_toNat_smul_eq_sum_neg_toNat_smul m (e g)).trans (k fun j => (-m j).toNat).symm))
  let Φ : Multiset (BoundedIrreducibleWeilCharacter x.k x.P) →+ ℂ := Multiset.sumAddMonoidHom.comp ((Multiset.mapAddMonoidHom
    fun c : BoundedIrreducibleWeilCharacter x.k x.P => c.1 (Phi x.k x.P) ^ n).comp
      ⟨⟨Multiset.filter IsUnramifiedIrreducible, Multiset.filter_zero _⟩, Multiset.filter_add _⟩)
  have hΦ : ∀ θ, UnramifiedPowerSum x θ n = Φ (boundedConstituents x.k x.P θ) := fun θ => by simp [UnramifiedPowerSum, Φ]
  have := congrArg Φ this
  simp only [map_sum, map_nsmul, ← hΦ] at this
  rw [← sub_eq_zero, ← sum_sub_distrib] at this
  refine (sum_congr rfl fun i _ => ?_).trans this
  rw [nsmul_eq_mul, nsmul_eq_mul, ← sub_mul, ← Int.cast_natCast, ← Int.cast_natCast (-m i).toNat,
    ← Int.cast_sub, Int.toNat_sub_toNat_neg]
end ClassFieldsTheory.D
end
end
section
set_option autoImplicit false
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Finset Filter
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ClassFieldsTheory.D
variable {k L : Fld} [NumberField k] [NumberField L]
lemma eig_ind (S U : Subgroup G) [(U.subgroupOf S).FiniteIndex] (g : S) : ∃ c : ℂ, c ≠ 0 ∧
    ∀ (χ : U →* ℂˣ) (χ' : U.subgroupOf S →* ℂˣ),
    (∀ (g : U.subgroupOf S) (g' : U), ((g : S) : G) = g' → χ' g = χ g') →
    Eig (fun n => induceCharacter S U (th χ) (g ^ n)) (MonoidHom.transfer χ' g * c) := by
  obtain ⟨c, c0, h⟩ := det_induced_eq_transfer_mul (U.subgroupOf S) g
  exact ⟨c, c0, fun χ χ' e => (h χ').congr fun n => ind_char χ χ' e (g ^ n)⟩
lemma transfer_eq_one_of_trivial_on_normal₂ {S U M : Subgroup G} [(U.subgroupOf S).FiniteIndex] [hM : M.Normal] {χ' : U.subgroupOf S →* ℂˣ}
    (h : ∀ g : U.subgroupOf S, ((g : S) : G) ∈ M → χ' g = 1) (g : S) (hg : (g : G) ∈ M) :
    MonoidHom.transfer χ' g = 1 := by
  let := (U.subgroupOf S).fintypeQuotientOfFiniteIndex
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  exact prod_eq_one fun q _ => h _ (hM.conj_mem' _ (pow_mem hg _) _)
lemma hasFiniteLevel_one₂ {H : Subgroup G} : HasFiniteLevel₄ (1 : H →* ℂˣ) := ⟨⊥, inferInstance, fun _ _ => rfl⟩
lemma hecke_one : hecke k (1 : Gal k →* ℂˣ) = 1 := hecke_eq fun _ _ _ => rfl
lemma ae_unr (k : Fld) [NumberField k] (N : Fld) [FiniteDimensional ℚ N] : ∃ S : Finset (Pl k), ∀ v ∉ S,
    ∀ P : Ideal Zb, P.under (𝓞 k) = v.asIdeal → Ine P ≤ Gal N := by
  obtain ⟨n, n0, h⟩ := ram_finite N
  have : {v : Pl k | (n : 𝓞 k) ∈ v.asIdeal}.Finite := (Ideal.finite_factors (I := Ideal.span {(n : 𝓞 k)})
    (by simpa using n0)).subset fun v hv => Ideal.dvd_span_singleton.2 hv
  exact ⟨this.toFinset, fun v hv P e => h P fun hn => hv (this.mem_toFinset.2
    (show _ ∈ v.asIdeal from e ▸ (nat_mem_under k P n).2 hn))⟩
variable (h : k ≤ L)
lemma transfer_frobenius_eq_prod (hc' : CFT) [((Gal L).subgroupOf (Gal k)).FiniteIndex] (v : Pl k)
    (e : ∀ w ∈ placesOver₅ h v, LocalInertiaGroup k (ptV L w).P ≤ Gal L) {χ : Gal L →* ℂˣ} (hχ : HasFiniteLevel₄ χ)
    (χ' : (Gal L).subgroupOf (Gal k) →* ℂˣ)
    (e' : ∀ (g : (Gal L).subgroupOf (Gal k)) (g' : Gal L), ((g : Gal k) : G) = g' → χ' g = χ g')
    (u : ∀ w ∈ placesOver₅ h v, UnrAt (hecke L χ) w) :
    (MonoidHom.transfer χ' ⟨_, weilGroup_le_galoisGroup₂ (ptV k v) (phi_W _)⟩ : ℂ) = ∏ w ∈ placesOver₅ h v, hc (hecke L χ) w := by
  obtain ⟨c, c0, H⟩ := eig_ind (Gal k) (Gal L) ⟨_, weilGroup_le_galoisGroup₂ (ptV k v) (phi_W _)⟩
  have K : ∀ {χ : Gal L →* ℂˣ}, HasFiniteLevel₄ χ → (∀ w ∈ placesOver₅ h v, UnrAt (hecke L χ) w) →
      Eig (fun n => induceCharacter (Gal k) (Gal L) (th χ) (Phi k (ptV k v).P ^ n))
        (∏ w ∈ placesOver₅ h v, (-1) ^ (ff h w + 1) * hc (hecke L χ) w) := fun hχ u =>
    (eig_sum _ fun w _ => eig_cyc (residueDegree_pos₃ h w) _).congr fun n =>
      (mackey_ind h v hχ (pow_mem (phi_W (ptV k v)) n)).trans (sum_congr rfl fun w hw => by
        refine (mackeyComponent_frobenius_pow h hc' hw hχ (u w hw) (e w hw) n).trans ?_
        rw [unramifiedPowerSum_mackeyComponent h hc' hw]; simp only [u w hw, true_and])
  have u1 : ∀ w, UnrAt (hecke L (1 : Gal L →* ℂˣ)) w := fun w _ _ => by rw [hecke_one]; rfl
  have a := (H χ χ' e').uniq (K hχ u)
  have b := (H 1 1 fun _ _ _ => rfl).uniq (K hasFiniteLevel_one₂ fun w _ => u1 w)
  rw [transfer_eq_one_of_trivial_on_normal₂ (M := ⊤) (fun _ _ => rfl) _ trivial] at b
  simp only [hc, if_pos (u1 _)] at b
  simp only [hecke_one, MonoidHom.one_apply, Units.val_one, mul_one, one_mul] at b
  rw [prod_mul_distrib, ← b, mul_comm c] at a
  exact mul_right_cancel₀ c0 a
def ioR : IdeleGroup₄ k →* IdeleGroup₄ L :=
  ((MonoidHom.pi fun w => (Pi.evalMonoidHom _ (reBelow h w)).comp ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _))).prod
    1).prod ((MonoidHom.snd _ _).comp (io (ic h)))
lemma finiteComponent_ideleInclusion₂ (a w) : evI w (ioR h a) = evI w (io (ic h) a) := rfl
lemma ideleInclusion_real (a w) : (ioR h a).1.1 w = a.1.1 (reBelow h w) := rfl
lemma ideleInclusion_principal (u : kˣ) : ∃ z, ioR h (principalIdele₄ k u) * ((1, z), 1) = principalIdele₄ L (un (ic h) u) := by
  refine ⟨(principalIdele₄ L (un (ic h) u)).1.2, idele_ext₃ (Prod.ext (funext fun w => Units.ext ?_) (one_mul _)) fun w => ?_⟩
  · refine (mul_one _).trans (Complex.ofReal_injective ?_)
    refine (InfinitePlace.embedding_of_isReal_apply (reBelow h w).2 _).trans
      (Eq.trans ?_ (InfinitePlace.embedding_of_isReal_apply w.2 _).symm)
    exact congrArg (· (u : k)) (InfinitePlace.comap_embedding_of_isReal _ (reBelow h w).2)
  · rw [map_mul, ideleComponent_infinite_eq_one₂, mul_one, finiteComponent_ideleInclusion₂, ideleInclusion_principalIdele₂]
lemma finiteComponent_localIdele_eq_dite {K : Type} [Field K] [NumberField K] (v w : Pl K) (a) :
    evI w (atI v a) = if e : v = w then e ▸ a else 1 := by
  split_ifs with e
  · subst e; exact (isLocalIdeleAtFinitePlace_localIdele v a).self
  · exact (isLocalIdeleAtFinitePlace_localIdele v a).ne (Ne.symm e)
lemma ideleInclusion_localIdele (v) (a : (FinitePlaceCompletion v)ˣ) (b : ∀ w : Pl L, (FinitePlaceCompletion w)ˣ)
    (e : ∀ w ∈ placesOver₅ h v, Up (ptV k v) (ptV L w) a (b w)) :
    ioR h (atI v a) = ∏ w ∈ placesOver₅ h v, atI w (b w) := by
  refine idele_ext₃ ?_ fun u => ?_
  · rw [Prod.fst_prod, prod_eq_one fun w _ => (isLocalIdeleAtFinitePlace_localIdele w _).1]
    exact Prod.ext (funext fun w => by rw [ideleInclusion_real, (isLocalIdeleAtFinitePlace_localIdele v a).1]; rfl) rfl
  · rw [map_prod, finiteComponent_ideleInclusion₂]
    by_cases hu : u ∈ placesOver₅ h v
    · rw [prod_eq_single_of_mem u hu fun w _ ne => (isLocalIdeleAtFinitePlace_localIdele w _).ne ne.symm, (isLocalIdeleAtFinitePlace_localIdele u _).self,
        ideleComponent_ideleInclusion₂ (mem_placesOverHom.1 hu) (isContinuousExtension_placesOverHom ⟨u, hu⟩), (isLocalIdeleAtFinitePlace_localIdele v a).self]
      exact Units.ext (e u hu _ ((isExt_iff (x := ptV k v) (y := ptV L u) h).2 (isContinuousExtension_placesOverHom ⟨u, hu⟩))).symm
    · rw [prod_eq_one fun w hw => (isLocalIdeleAtFinitePlace_localIdele w _).ne fun e : u = w => hu (e ▸ hw),
        ideleComponent_ideleInclusion₂ (liesOver_placeBelow₂ _ u) (liesOver_placeBelow₂ _ u).ex.choose_spec,
        (isLocalIdeleAtFinitePlace_localIdele v _).ne fun e : und _ u = v => hu (mem_placesOverHom.2 (e ▸ liesOver_placeBelow₂ _ u)), map_one]
lemma ex_up (v) (a : (FinitePlaceCompletion v)ˣ) : ∃ b : ∀ w : Pl L, (FinitePlaceCompletion w)ˣ, ∀ w ∈ placesOver₅ h v, Up (ptV k v) (ptV L w) a (b w) :=
  ⟨fun w => if hw : w ∈ placesOver₅ h v then un (exT ⟨w, hw⟩) a else 1, fun w hw f hf => by
    simp only [dif_pos hw]
    rw [((isExt_iff (x := ptV k v) (y := ptV L w) h).1 hf).uniq (isContinuousExtension_placesOverHom ⟨w, hw⟩)]; rfl⟩
lemma isOpen_ker_comp_ideleInclusion₂ (hO : T.OpenSub) {η : IdeleGroup₄ L →* ℂˣ} (h1 : IsOpen (η.ker : Set (IdeleGroup₄ L)))
    (h2 : ∀ w, IsOpen ((η.comp (atI w)).ker : Set (FinitePlaceCompletion w)ˣ)) : IsOpen ((η.comp (ioR h)).ker : Set (IdeleGroup₄ k)) := by
  obtain ⟨a1, ⟨S, a2⟩, -, a3⟩ := hO L _ h1
  have f := fun w : Pl L => (liesOver_placeBelow₂ (ic h) w).ex.choose_spec
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [(isOpen_idelesUnitOutside ∅).mem_nhds (one_mem _), (eventually_all_finset S).2 fun w _ =>
    (((h2 w).preimage (Continuous.units_map _ (f w).1)).preimage (continuous_ideleComponent₄ _)).mem_nhds (x := 1)
      (by simp only [Set.mem_preimage, map_one]; exact one_mem _),
    eventually_all.2 fun v : RealInfinitePlace₂ k => (isOpen_lt (continuous_const (y := (0 : ℝ))) (Units.continuous_val.comp ((continuous_apply v).comp
      (continuous_fst.comp continuous_fst)))).mem_nhds (x := (1 : IdeleGroup₄ k)) (by simp)] with a b1 b2 b3
  refine a3 _ (fun w => ?_) fun w => a1 ⟨rfl, fun w' => ?_⟩
  · rw [finiteComponent_ideleInclusion₂, ideleComponent_ideleInclusion₂ (liesOver_placeBelow₂ _ w) (f w)]
    by_cases hw : w ∈ S
    · exact b2 w hw
    · refine a2 _ (isLocalIdeleAtFinitePlace_localIdele ..).1 (fun u => ?_) fun u hu => (isLocalIdeleAtFinitePlace_localIdele ..).ne fun e => hw (e ▸ hu)
      rw [finiteComponent_localIdele_eq_dite]; split_ifs with e
      · subst e
        obtain ⟨e, -, he⟩ := (f w).val (liesOver_placeBelow₂ _ w)
        exact mem_completionUnits_iff_valued.2 ((he _).trans (by rw [mem_idelesUnitOutside₂.1 b1 _ (by simp), one_pow]))
      · exact one_mem _
  · show 0 < ((Pi.mulSingle w _ : RealInfinitePlace₂ L → ℝˣ) w' : ℝ)
    rw [Pi.mulSingle_apply]; split_ifs
    · exact b3 _
    · simp
abbrev mid {v w} (hw : w ∈ placesOver₅ h v) : Pt := mvP (ptV k v) _ (ptV L w).max (under_prime_eq_of_mem_placesOver h hw)
lemma mid_le {v w} (hw : w ∈ placesOver₅ h v) : (mid h hw).IsLocalExtension (ptV L w) := ⟨h, rfl⟩
omit h in
lemma order_eq_ramificationIndex_mul {x y : Pt} (l : x.IsLocalExtension y) {a b} (e : Up x y a b) :
    od b = (LocalInertiaGroup y.k x.P).relIndex (LocalInertiaGroup x.k x.P) * od a := by
  obtain ⟨f, hf, -⟩ := F.ext x y l
  rw [completion_ord_eq_iff, e f hf, L.ex_val ((isExt_iff l.1).1 hf) (L.val_e l), completion_valued_eq_exp_neg_ord₂, ← WithZero.exp_nsmul]; simp
omit h in
lemma order_eq_of_unramified {x y : Pt} (l : x.IsLocalExtension y) {a b} (e : Up x y a b) (u : LocalInertiaGroup x.k x.P ≤ Gal y.k) : od b = od a := by
  rw [order_eq_ramificationIndex_mul l e, Subgroup.relIndex_eq_one.2 (show LocalInertiaGroup x.k x.P ≤ LocalInertiaGroup y.k x.P from fun g hg => ⟨hg.1, u hg⟩)]; simp
omit h in
lemma open_ker {x : Pt} {χ : x.Kˣ →* ℂˣ} (h : Continuous χ) : IsOpen (χ.ker ⊓ CompletionUnits x.v : Subgroup x.Kˣ).carrier := by
  obtain ⟨n, hn⟩ := exists_principalUnits_le_ker χ h
  exact Subgroup.isOpen_mono (H₁ := PrincipalUnits₅ x.v n) (fun a ha => ⟨hn a ha, mem_completionUnits_iff_valued.2 ha.1⟩) (isOpen_principalUnits₃ _ _)
end ClassFieldsTheory.D
namespace ClassFieldsTheory
open D
theorem globVer (hc' : CFT) (hA : T.WeakApproximation₃) (hO : T.OpenSub) : T.GlobalTransferIdeles := by
  intro k L _ _ h N₀ fd χ χ' _ h1 h2 v a b hb
  have hχ : HasFiniteLevel₄ χ := ⟨N₀, fd, h1⟩
  obtain ⟨N, _, _, n1, n2⟩ := exists_normal_gal_le_gal fd (inferInstance : FiniteDimensional ℚ L)
  have t1 := transfer_eq_one_of_trivial_on_normal₂ (M := Gal N) (χ' := χ') fun g hg => (h2 g ⟨_, g.2⟩ rfl).trans (h1 _ (n1 hg))
  have hV : HasFiniteLevel₄ (MonoidHom.transfer χ') := ⟨N, inferInstance, t1⟩
  obtain ⟨S, hS⟩ := ae_unr k N
  have := hA k (hecke k (MonoidHom.transfer χ') / (hecke L χ).comp (ioR h)).ker S ?_ ?_ fun v hv a => ?_
  · have := div_eq_one.1 (MonoidHom.mem_ker.1 (this.ge (Subgroup.mem_top (atI v a))))
    rw [this, MonoidHom.comp_apply, ideleInclusion_localIdele h v a b hb, map_prod]
  · refine Subgroup.isOpen_mono (H₁ := _ ⊓ _) (fun a ha => ?_) ((hV.hk hc').1.inter (isOpen_ker_comp_ideleInclusion₂ h hO (hχ.hk hc').1
      fun w => Subgroup.isOpen_mono inf_le_left (open_ker (lc_cont hc' (ptV L w) hχ))))
    exact div_eq_one.2 (Eq.trans ha.1 (Eq.symm ha.2))
  · rintro _ ⟨u, rfl⟩
    obtain ⟨z, hz⟩ := ideleInclusion_principal h u
    have := (hχ.hk hc').2 (un (ic h) u)
    rw [← hz, map_mul, (hecke_inf hc'.gr L hχ.cont).2, mul_one] at this
    exact div_eq_one.2 (((hV.hk hc').2 u).trans this.symm)
  have i1 : ∀ w ∈ placesOver₅ h v, Ine (ptV L w).P ≤ Gal N := fun w hw => hS v hv _ (under_prime_eq_of_mem_placesOver h hw)
  have u : ∀ w ∈ placesOver₅ h v, UnrAt (hecke L χ) w := fun w hw =>
    (lc_unr hc' (ptV L w) hχ).2 fun g hg => h1 g (n1 (i1 w hw hg.1))
  have u' : UnrAt (hecke k (MonoidHom.transfer χ')) v :=
    (lc_unr hc' (ptV k v) hV).2 fun g hg => t1 g (hS v hv _ (ptV k v).ov hg.1)
  obtain ⟨b, hb⟩ := ex_up h v a
  refine div_eq_one.2 (Units.ext ?_)
  rw [MonoidHom.comp_apply, ideleInclusion_localIdele h v a b hb, map_prod]
  refine (congrArg _ (unr_val (η := lc (ptV k v) _) u' (order_localReciprocity_frobenius hc' (ptV k v)) a)).trans ?_
  rw [lc_rec hc' _ hV, Units.val_zpow_eq_zpow_val]
  refine (congrArg (· ^ od a) (transfer_frobenius_eq_prod h hc' v (fun w hw g hg => n2 (i1 w hw hg.1)) hχ χ' h2 u)).trans ?_
  rw [Units.coe_prod, ← prod_zpow]
  refine prod_congr rfl fun w hw => ?_
  rw [hc, if_pos (u w hw), ← Units.val_zpow_eq_zpow_val]
  refine congrArg _ (Eq.trans ?_ (unr_val (η := lc (ptV L w) χ) (u w hw) (ex_pi w).choose_spec (b w)).symm)
  rw [order_eq_of_unramified (mid_le h hw) (hb w hw) fun g hg => n2 (i1 w hw hg.1)]; rfl
end ClassFieldsTheory
end
end
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped NumberField Pointwise Classical Topology Valued
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Finset Filter MeasureTheory WithZero
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ClassFieldsTheory.D
variable {x y z : Pt}
lemma cond_spec {χ : x.Kˣ →* ℂˣ} (h : Continuous χ) : ∀ u ∈ PrincipalUnits₅ x.v (-(cond x χ : ℤ)), χ u = 1 := by
  obtain ⟨n, hn⟩ := exists_principalUnits_le_ker χ h
  have := Nat.sInf_mem (s := {m : ℕ | ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 →
    Valued.v ((u : x.K) - 1) ≤ exp (-(m : ℤ)) → χ u = 1})
    ⟨(-n).toNat, fun u a b => hn u ⟨a, b.trans (exp_le_exp.2 (by omega))⟩⟩
  exact fun u hu => this u hu.1 hu.2
lemma cond_le {χ : x.Kˣ →* ℂˣ} {n : ℕ} (h : ∀ u ∈ PrincipalUnits₅ x.v (-(n : ℤ)), χ u = 1) : cond x χ ≤ n :=
  Nat.sInf_le fun u a b => h u ⟨a, b⟩
lemma principalUnits_mono {K : Type} [Field K] [NumberField K] {v : Pl K} {m n : ℤ} (h : m ≤ n) : PrincipalUnits₅ v m ≤ PrincipalUnits₅ v n :=
  fun _ ha => ⟨ha.1, ha.2.trans (exp_le_exp.2 h)⟩
lemma mem_PU_zero_of_mem_OU {K : Type} [Field K] [NumberField K] {v : Pl K} {u} (h : u ∈ CompletionUnits v) : u ∈ PrincipalUnits₅ v 0 :=
  ⟨mem_completionUnits_iff_valued.1 h, Valuation.map_sub_le _ (mem_completionUnits_iff_valued.1 h).le (by simp)⟩
lemma cond_zero {χ : x.Kˣ →* ℂˣ} (h : Continuous χ) : cond x χ = 0 ↔ ∀ u ∈ CompletionUnits x.v, χ u = 1 :=
  ⟨fun e u hu => cond_spec h u (by rw [e]; exact mem_PU_zero_of_mem_OU hu),
    fun H => Nat.le_zero.1 (cond_le fun u hu => H u (mem_completionUnits_iff_valued.2 hu.1))⟩
lemma od_epsilon_unif_eq_one (x : Pt) : od (Classical.epsilon fun π : x.Kˣ => x.Unif π) = 1 :=
  completion_ord_eq_iff.2 (Classical.epsilon_spec (p := fun π : x.Kˣ => x.Unif π) ((ex_pi x.v).imp fun _ h => completion_ord_eq_iff.1 h))
abbrev ep (x : Pt) (χ : x.Kˣ →* ℂˣ) : ℂ := tate x χ (psi x) (sd x (psi x))
structure IsLocalFieldIsometry (x y : Pt) (F : x.K ≃+* y.K) : Prop where
  val : ∀ a, Valued.v (F a) = Valued.v a
  q : y.q = x.q
  psi : ∀ a, psi y (F a) = psi x a
lemma cont_of_val {F : x.K →+* y.K} (h : ∀ a, Valued.v (F a) = Valued.v a) : Continuous F :=
  continuous_of_continuousAt_zero F (by
    rw [ContinuousAt, map_zero]
    intro s hs
    obtain ⟨n, hn⟩ := small y.v hs
    rw [Filter.mem_map]
    filter_upwards [(open_le x.v n).mem_nhds (x := 0) (by simp)] with a ha using hn _ ((h a).trans_le ha))
lemma IsLocalFieldIsometry.symm {F} (h : IsLocalFieldIsometry x y F) : IsLocalFieldIsometry y x F.symm :=
  ⟨fun a => by rw [← h.val, F.apply_symm_apply], h.q.symm, fun a => by rw [← h.psi, F.apply_symm_apply]⟩
lemma IsLocalFieldIsometry.od {F} (h : IsLocalFieldIsometry x y F) (a) : od (un F.toRingHom a) = od a := congrArg (-log ·) (h.val a)
lemma IsLocalFieldIsometry.om {F} (h : IsLocalFieldIsometry x y F) (s a) : E.om y s (un F.toRingHom a) = E.om x s a := Units.ext (by
  rw [E.coe_normQuasicharacter, E.coe_normQuasicharacter, h.q]; exact congrArg (fun n : ℤ => (x.q : ℂ) ^ (-(n : ℂ) * s)) (h.od a))
lemma unitsMap_surjective_of_ringEquiv (F : x.K ≃+* y.K) (b : y.Kˣ) : ∃ a, b = un F.toRingHom a :=
  ⟨un F.symm.toRingHom b, Units.ext (F.apply_symm_apply _).symm⟩
lemma IsLocalFieldIsometry.ep {F} (h : IsLocalFieldIsometry x y F) : ∃ c : ℂ, c ≠ 0 ∧ ∀ (χ : x.Kˣ →* ℂˣ) (χ' : y.Kˣ →* ℂˣ), Continuous χ →
    (∀ a, χ' (un F.toRingHom a) = χ a) → ep y χ' = c * ep x χ := by
  have c1 : Continuous F := cont_of_val (F := F.toRingHom) h.val
  have c2 : Continuous F.symm := cont_of_val (F := F.symm.toRingHom) h.symm.val
  have := (psi'.sd x _ (psi_good x)).1
  have := (psi'.sd y _ (psi_good y)).1
  have i : ((sd x (WeilDeligneTheory.psi x)).map F).IsAddHaarMeasure := F.toAddEquiv.isAddHaarMeasure_map _ c1 c2
  have e := Measure.isAddLeftInvariant_eq_smul (sd y (WeilDeligneTheory.psi y)) ((sd x (WeilDeligneTheory.psi x)).map F)
  have p := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (sd y (WeilDeligneTheory.psi y)) ((sd x (WeilDeligneTheory.psi x)).map F)
  generalize Measure.addHaarScalarFactor (sd y (WeilDeligneTheory.psi y)) ((sd x (WeilDeligneTheory.psi x)).map F) = c at e p
  let M : x.K ≃ᵐ y.K := (Homeomorph.mk F.toEquiv c1 c2).toMeasurableEquiv
  refine ⟨(c : ℝ), by simpa using p.ne', fun χ χ' hχ H => ?_⟩
  have e1 : cond y χ' = cond x χ := congrArg sInf (Set.ext fun m => ⟨fun a u b c => (H u).symm.trans
    (a _ ((h.val u).trans b) (by rw [← h.val, map_sub, map_one] at c; exact c)), fun a u b c => by
      obtain ⟨u, rfl⟩ := unitsMap_surjective_of_ringEquiv F u
      exact (H u).trans (a u ((h.val u).symm.trans b) (by rw [← h.val, map_sub, map_one]; exact c))⟩)
  have e2 : nPsi y (WeilDeligneTheory.psi y) = nPsi x (WeilDeligneTheory.psi x) := congrArg sSup (Set.ext fun m =>
    ⟨fun a u b => (h.psi u).symm.trans (a _ ((h.val u).trans_le b)),
      fun a u b => (h.symm.psi u).symm.trans (a _ ((h.symm.val u).trans_le b))⟩)
  unfold D.ep tate
  rw [e1, e2, e]
  split_ifs with h0
  · obtain ⟨a, ha⟩ := unitsMap_surjective_of_ringEquiv F (Classical.epsilon fun π : y.Kˣ => y.Unif π)
    have := od_epsilon_unif_eq_one y
    rw [ha, h.od] at this
    rw [ha, H, unr_val ((cond_zero hχ).1 h0) (od_epsilon_unif_eq_one x) a, this, zpow_one, h.q, measureReal_nnreal_smul_apply,
      show Measure.map F _ = Measure.map M _ from rfl, measureReal_def, M.map_apply,
      show M ⁻¹' y.O = x.O from Set.ext fun a => (congrArg (· ≤ 1) (h.val a)).to_iff]
    simp [measureReal_def]; ring
  · rw [Measure.restrict_smul, integral_smul_nnreal_measure, show Measure.map F _ = Measure.map M _ from rfl,
      setIntegral_map_equiv, show M ⁻¹' {a | Valued.v a = _} = {a | Valued.v a = _} from
        Set.ext fun a => (h.val a).congr_left]
    refine congrArg ((c : ℂ) * ·) (congrArg _ (funext fun a => ?_))
    show (if h : F a = 0 then (0 : ℂ) else _ * (WeilDeligneTheory.psi y (F a) : ℂ)) = _
    by_cases ha : a = 0
    · simp [ha]
    · rw [dif_neg ha, dif_neg (by simpa using ha), h.psi, ← H]
      exact congrArg (fun u => (((χ' u)⁻¹ : ℂˣ) : ℂ) * _) (Units.ext rfl)
lemma isExt_comp (l : x.IsLocalExtension y) {f g} (hf : x.IsExt y f) (hg : y.IsExt z g) : x.IsExt z (g.comp f) :=
  ⟨hg.1.comp hf.1, fun a b e => (congrArg g (hf.2 a ⟨a, l.1 a.2⟩ rfl)).trans (hg.2 _ b e)⟩
lemma rk1 {A B : Type} [Field A] [Field B] (f : A →+* B) (d : letI := f.toAlgebra; Module.finrank A B = 1) :
    letI := f.toAlgebra
    Function.Bijective f ∧ (∀ a, Algebra.trace A B (f a) = a) ∧ ∀ b, f (Algebra.norm A b) = b := by
  let _ := f.toAlgebra
  exact ⟨Algebra.finrank_eq_one_iff_bijective_algebraMap.1 d,
    fun a => (Algebra.trace_algebraMap a).trans (by rw [d, one_smul]), norm_one d⟩
lemma deg1 (hc : CFT) (l : x.IsLocalExtension y) (e : y.D = x.D) : ∃ F : x.K ≃+* y.K, x.IsExt y F.toRingHom ∧ IsLocalFieldIsometry x y F ∧
    y.W = x.W ∧ ∀ (w : x.W) (w' : y.W), (w : G) = w' → weilReciprocityMap y w' = un F.toRingHom (weilReciprocityMap x w) := by
  obtain ⟨f, hf, -⟩ := F.ext x y l
  have d := locDeg l hf
  rw [e, Subgroup.relIndex_self] at d
  have hf' := (isExt_iff l.1).1 hf
  obtain ⟨b, b1, b2⟩ := rk1 f d
  obtain ⟨w1, j, -, w2, -, -, w3⟩ := weil.sub x y l
  have w4 : y.W = x.W := w1.trans (inf_eq_left.2 fun g hg => (e.ge ((weil.le x).2 hg)).2)
  rw [w4, Subgroup.relIndex_self] at w3
  refine ⟨RingEquiv.ofBijective f b, hf, ⟨val_eq hf' (F.liesOver_inclusion_of_le l) b.2, ?_, fun a => ?_⟩, w4, fun w w' ew => ?_⟩
  · rw [w2, Nat.eq_one_of_mul_eq_one_left w3.symm, pow_one]
  · rw [psi_tr l, tr_eq l.1 hf']
    exact congrArg _ (b1 a)
  · refine Units.ext (Eq.trans (b2 _).symm (congrArg f ?_))
    rw [rec_norm hc x y l w w' ew, localNorm_eq₂ l.1 hf']

lemma le_of_Gal {a b : Fld} (h : Gal b ≤ Gal a) : a ≤ b :=
  fun _ hx => mem_of_fixed fun _ hg => mem_Gal.1 (h hg) _ hx
lemma glob (x : Pt) (N₀ : Fld) (fd : FiniteDimensional ℚ N₀) : ∃ N : Fld, FiniteDimensional ℚ N ∧ (Gal N).Normal ∧
    Gal N ≤ Gal N₀ ∧ Gal N ≤ Gal x.k ∧ ∀ k : Fld, Gal k = x.D ⊔ Gal N → IsTotallyComplex k := by
  obtain ⟨p, hp, pP⟩ := exists_prime_under x.P
  obtain ⟨a, ha⟩ : ∃ a : Qb, a ^ 2 - a + p = 0 := by
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 4 * p : Qb) two_pos
    exact ⟨(1 + d) / 2, by linear_combination hd / 4⟩
  have ia : IsIntegral ℤ a := ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (p : ℤ), by monicity!, by simpa using ha⟩
  let α : Zb := ⟨a, ia⟩
  have hα : α * (1 - α) = p := Subtype.ext (by
    show a * (1 - a) = p
    linear_combination -ha)
  have fx : ∀ g ∈ Dec x.P, g a = a := fun g hg => by
    have h1 : (g a - a) * (g a - (1 - a)) = 0 := by
      have := congrArg g ha
      simp only [map_add, map_sub, map_pow, map_natCast, map_zero] at this
      linear_combination this - ha
    refine (mul_eq_zero.1 h1).elim sub_eq_zero.1 fun h2 => (x.max.ne_top ((Ideal.eq_top_iff_one _).2 ?_)).elim
    have h3 : g • α = 1 - α := Subtype.ext (sub_eq_zero.1 h2)
    have h4 := smul_mem_iff_of_Dec hg α
    rw [h3] at h4
    have h5 := x.max.isPrime.mem_or_mem (hα ▸ pP)
    simpa using x.P.add_mem (h5.elim id h4.1) (h5.elim h4.2 id)
  obtain ⟨N₁, f1, -, a1, a2⟩ := exists_normal_gal_le_gal fd x.fd
  obtain ⟨N, f2, nN, a3, a4⟩ := exists_normal_gal_le_gal f1 (fd_adjoin a)
  refine ⟨N, f2, nN, a3.trans a1, a3.trans a2, fun k hk => ⟨fun v => ?_⟩⟩
  have ak : a ∈ k := mem_of_fixed fun g hg => (sup_le (fun g hg => mem_Gal_adjoin.2 (fx g hg.1)) a4 :
    x.D ⊔ Gal N ≤ Gal (IntermediateField.adjoin ℚ {a})) (hk.le hg) |> mem_Gal_adjoin.1
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  intro hv
  have h1 : (⟨a, ak⟩ : k) ^ 2 - ⟨a, ak⟩ + p = 0 := Subtype.ext ha
  have := congrArg (InfinitePlace.embedding_of_isReal hv) h1
  simp only [map_add, map_sub, map_pow, map_natCast, map_zero] at this
  have : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  nlinarith [sq_nonneg (InfinitePlace.embedding_of_isReal hv ⟨a, ak⟩ - 1 / 2)]
lemma ext_char {W U M : Subgroup G} [M.Normal] (l : W ≤ U) (d : ∀ u ∈ U, ∃ w ∈ W, w⁻¹ * u ∈ M) (η : W →* ℂˣ)
    (h : ∀ w : W, (w : G) ∈ M → η w = 1) :
    ∃ χ : U →* ℂˣ, (∀ g : U, (g : G) ∈ M → χ g = 1) ∧ ∀ w : W, χ ⟨w, l w.2⟩ = η w := by
  let φ := (QuotientGroup.mk' (M.subgroupOf U)).comp (Subgroup.inclusion l)
  have s : Function.Surjective φ := fun q => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨w, hw, e⟩ := d u u.2
    exact ⟨⟨w, hw⟩, QuotientGroup.eq.2 e⟩
  let χ := φ.liftOfSurjective s ⟨η, fun w hw => h w ((QuotientGroup.eq_one_iff (Subgroup.inclusion l w)).1 hw)⟩
  have hχ : ∀ w, χ (φ w) = η w := MonoidHom.liftOfRightInverse_comp_apply _ _ _ _
  refine ⟨χ.comp (QuotientGroup.mk' _), fun g hg => ?_, hχ⟩
  rw [MonoidHom.comp_apply, show QuotientGroup.mk' _ g = 1 from (QuotientGroup.eq_one_iff _).2 hg, map_one]
section
variable {N k L : Fld} [FiniteDimensional ℚ N] [(Gal N).Normal]
lemma dense_sup (e : Gal k = x.D ⊔ Gal N) : ∀ u ∈ Gal k, ∃ w ∈ x.W, w⁻¹ * u ∈ Gal N := fun u hu => by
  obtain ⟨a, ha, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (e.le hu)
  obtain ⟨w, hw, h⟩ := weil.dense x N inferInstance a ha
  exact ⟨w, hw, mul_assoc _ a n ▸ mul_mem h hn⟩
lemma D_sup (e : Gal k = x.D ⊔ Gal N) (h : Dec x.P ⊓ Gal N ≤ x.D) : AutomorphyLiftingStatement.loc k x.P = x.D := by
  refine le_antisymm (fun g hg => ?_) fun g hg => ⟨hg.1, e.ge (le_sup_left (b := Gal N) hg)⟩
  obtain ⟨a, ha, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (e.le hg.2)
  exact mul_mem ha (h ⟨((Dec x.P).mul_mem_cancel_left ha.1).1 hg.1, hn⟩)
lemma W_sup (l : x.IsLocalExtension y) (e' : Gal L = y.D ⊔ Gal N) (h : Dec y.P ⊓ Gal N ≤ y.D) {g} (hg : g ∈ x.W) :
    g ∈ Gal L ↔ g ∈ y.W := by
  rw [E.memW l, ← D_sup e' h]
  exact ⟨fun a => ⟨hg, l.2 ▸ ((weil.le x).2 hg).1, a⟩, fun a => a.2.2⟩
lemma reps_glob (l : x.IsLocalExtension y) (e : Gal k = x.D ⊔ Gal N) (e' : Gal L = y.D ⊔ Gal N) (h : Dec y.P ⊓ Gal N ≤ y.D)
    {T} {r : T → G} (H : Reps x.W y.W r) : Reps (Gal k) (Gal L) r := by
  refine ⟨fun t => e.ge (le_sup_left (b := Gal N) ((weil.le x).2 (H.mem t))), fun s hs => ?_, fun t t' a =>
    H.inj _ _ ((W_sup l e' h (mul_mem (inv_mem (H.mem t)) (H.mem t'))).1 a)⟩
  obtain ⟨w, hw, b⟩ := dense_sup e s hs
  obtain ⟨t, ht⟩ := H.ex w hw
  have := mul_mem ((W_sup l e' h (mul_mem (inv_mem (H.mem t)) hw)).2 ht) (e'.ge (le_sup_right (a := y.D) b))
  exact ⟨t, by simpa [mul_assoc] using this⟩
lemma weilGroup_subgroupOf_finiteIndex (l : x.IsLocalExtension y) : (y.W.subgroupOf x.W).FiniteIndex := (weil.sub x y l).2.choose_spec.2.2.2.1
lemma ind_glob (l : x.IsLocalExtension y) (e : Gal k = x.D ⊔ Gal N) (e' : Gal L = y.D ⊔ Gal N) (h : Dec y.P ⊓ Gal N ≤ y.D)
    {χ : Gal L →* ℂˣ} {η : y.W →* ℂˣ} (c : ∀ (w : y.W) hw, χ ⟨w, hw⟩ = η w) {g} (hg : g ∈ x.W) :
    induceCharacter x.W y.W (th η) g = induceCharacter (Gal k) (Gal L) (th χ) g := by
  obtain ⟨T, _, r, H⟩ := exists_reps _ _ (weilGroup_subgroupOf_finiteIndex l)
  rw [ind_th η H hg, ind_th χ (reps_glob l e e' h H) (e.ge (le_sup_left (b := Gal N) ((weil.le x).2 hg)))]
  refine sum_congr rfl fun t _ => ?_
  have := W_sup l e' h (mul_mem (mul_mem (inv_mem (H.mem t)) hg) (H.mem t))
  by_cases a : (r t)⁻¹ * g * r t ∈ y.W
  · rw [th_mem _ a, th_mem _ (this.2 a), ← c]
  · rw [th_not _ a, th_not _ (mt this.1 a)]
lemma over_one [NumberField k] [NumberField L] (hk : k ≤ L) (e : Gal k = x.D ⊔ Gal N) (n : Gal N ≤ Gal L) :
    placesOver₅ hk (ptP k inferInstance x.P x.max).v = {(ptP L inferInstance x.P x.max).v} := by
  refine eq_singleton_iff_unique_mem.2 ⟨mem_placesOverHom.2 (F.liesOver_inclusion_of_le (x := ptP k inferInstance x.P x.max)
    (y := ptP L inferInstance x.P x.max) ⟨hk, rfl⟩), fun w hw => HeightOneSpectrum.ext ?_⟩
  obtain ⟨s, hs, a⟩ := trans_primes k (ptV L w).P x.P (under_prime_eq_of_mem_placesOver hk hw)
  obtain ⟨d, hd, b⟩ := dense_sup e s hs
  refine (ptV L w).ov.symm.trans (Same.under ⟨d⁻¹ * s, n b, ?_⟩)
  rw [mul_smul, ← a, eq_inv_smul_iff]; exact ((weil.le x).2 hd).1
end
end ClassFieldsTheory.D
end
end
section
set_option autoImplicit false
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Finset Filter
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ClassFieldsTheory.D
variable {x y : Pt}
lemma coe_normCharacter_eq_cpow (s) (a : x.Kˣ) : (E.om x s a : ℂ) = (x.q : ℂ) ^ (-(od a : ℂ) * s) := rfl
lemma normCharacter_inclusion_eq_pow (l : x.IsLocalExtension y) {a b} (e : Up x y a b) (s) : E.om y s b = E.om x s a ^ y.W.relIndex x.W := by
  obtain ⟨-, f, -, h1, -, -, h2⟩ := weil.sub x y l
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val, coe_normCharacter_eq_cpow, coe_normCharacter_eq_cpow, order_eq_ramificationIndex_mul l e, h1, h2, Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul, ← Complex.cpow_nat_mul, ← l.2]
  congr 1; push_cast; ring
lemma exists_normCharacter_eq_zpow (x : Pt) (c : ℂˣ) : ∃ s, ∀ a, E.om x s a = c ^ od a := by
  have q : Complex.log x.q ≠ 0 := by
    have : (1 : ℝ) < x.q := by exact_mod_cast (weil.phi x).2.2.1
    rw [← Complex.natCast_log]; exact_mod_cast (Real.log_pos this).ne'
  refine ⟨-(Complex.log c / Complex.log x.q), fun a => Units.ext ?_⟩
  rw [coe_normCharacter_eq_cpow, neg_mul_neg, Complex.cpow_int_mul, Complex.cpow_def_of_ne_zero (q_ne weil x), mul_div_cancel₀ _ q,
    Complex.exp_log c.ne_zero, Units.val_zpow_eq_zpow_val]
lemma split_char (hc : CFT) {χ : x.Kˣ →* ℂˣ} (h : Continuous χ) : ∃ (s : ℂ) (χ₀ : x.Kˣ →* ℂˣ) (N : Fld),
    FiniteDimensional ℚ N ∧ χ = χ₀ * E.om x s ∧ ∀ w : x.W, (w : G) ∈ Gal N → χ₀ (weilReciprocityMap x w) = 1 := by
  obtain ⟨π, hπ⟩ := ex_pi x.v
  obtain ⟨s, hs⟩ := exists_normCharacter_eq_zpow x (χ π)
  have o : IsOpen ((χ / E.om x s).ker : Set x.Kˣ) :=
    Subgroup.isOpen_mono inf_le_left (open_ker (h.div' (E.continuous_normQuasicharacter s)))
  obtain ⟨z, hz, e⟩ := (hc.le x _).2 ⟨o, finiteIndex_of_isOpen_of_uniformizer_mem₂ o hπ (show χ π / E.om x s π = 1 by simp [hs, hπ])⟩
  exact ⟨s, _, z.k, z.fd, MonoidHom.ext fun _ => (div_mul_cancel _ _).symm, fun w hw => e.ge ((((phi_spec hc.lr x).2 z hz).1 _ _
    (localArtinMap_weilReciprocityMap hc x w)).1 (inv_mem ((ab_D hz.1).ge ⟨weilGroup_le_loc w.2, hw⟩)))⟩
lemma cont_of_lev (hc : CFT) {χ : x.Kˣ →* ℂˣ} {N : Fld} [FiniteDimensional ℚ N]
    (h : ∀ w : x.W, (w : G) ∈ Gal N → χ (weilReciprocityMap x w) = 1) : Continuous χ := by
  obtain ⟨η, ⟨s, hs, a⟩, b⟩ := fac_rec hc (χ.comp (weilReciprocityMap x)) N fun g _ hg => h g hg
  refine cont_of_ker _ hs fun z hz => ?_
  obtain ⟨w, rfl⟩ := rec_surj hc x z
  exact (b w).symm.trans (a _ hz)
lemma inducedCharacter_one_eq_relIndex₂ (l : x.IsLocalExtension y) (χ : y.Kˣ →* ℂˣ) : induceCharacter x.W y.W (chQ y χ) 1 = y.W.relIndex x.W :=
  have := weilGroup_subgroupOf_finiteIndex l; ind_one (χ.comp (weilReciprocityMap y))
lemma det_induced_local_of_trivial_on_galois (hc : CFT) (hV : T.GlobalTransferIdeles) (l : x.IsLocalExtension y) (g : x.W) {c : ℂ}
    (H : Eig (fun n => induceCharacter x.W y.W (chQ y 1) (g ^ n)) c) {χ : y.Kˣ →* ℂˣ} {N₀ : Fld} (fd : FiniteDimensional ℚ N₀)
    (h : ∀ w : y.W, (w : G) ∈ Gal N₀ → χ (weilReciprocityMap y w) = 1) {b} (e : Up x y (weilReciprocityMap x g) b) :
    Eig (fun n => induceCharacter x.W y.W (chQ y χ) (g ^ n)) (χ b * c) := by
  obtain ⟨N, _, _, n1, n2, -⟩ := glob y N₀ fd
  obtain ⟨k, _, ek⟩ := fld_of_sub (x.D ⊔ Gal N) (N := N) inferInstance le_sup_right
  obtain ⟨L, _, eL⟩ := fld_of_sub (y.D ⊔ Gal N) (N := N) inferInstance le_sup_right
  have := nf k
  have := nf L
  have d2 : Dec y.P ⊓ Gal N ≤ y.D := inf_le_inf_left _ n2
  have d1 : Dec x.P ⊓ Gal N ≤ x.D := inf_le_inf_left _ (n2.trans (Gal_anti l.1))
  have hk : k ≤ L := le_of_Gal (by rw [ek, eL]; exact sup_le_sup_right ((ab_D l).le.trans inf_le_left) _)
  let x' := ptP k inferInstance x.P x.max
  let y' := ptP L inferInstance x.P x.max
  have lx : x.IsLocalExtension x' := ⟨le_of_Gal (by rw [show x'.k = k from rfl, ek]; exact sup_le loc_le (n2.trans (Gal_anti l.1))), rfl⟩
  have ly : y.IsLocalExtension y' := ⟨le_of_Gal (by rw [show y'.k = L from rfl, eL]; exact sup_le loc_le n2), l.2.symm⟩
  obtain ⟨Fx, x1, -, x2, x3⟩ := deg1 hc lx (D_sup ek d1)
  obtain ⟨Fy, y1, -, y2, y3⟩ := deg1 hc ly (by have := D_sup eL d2; rwa [← l.2] at this)
  have WL : y.W ≤ Gal L := y2.ge.trans (weilGroup_le_galoisGroup₂ y')
  obtain ⟨η, h1, h2⟩ := ext_char WL (dense_sup eL) (χ.comp (weilReciprocityMap y)) fun w hw => h w (n1 hw)
  have := gal_fi (inferInstance : FiniteDimensional ℚ L)
  obtain ⟨c', -, K⟩ := eig_ind (Gal k) (Gal L) ⟨g, weilGroup_le_galoisGroup₂ x' (x2.ge g.2)⟩
  have a := (K 1 1 fun _ _ _ => rfl).uniq (H.congr fun n =>
    (ind_glob l ek eL d2 (χ := 1) (η := (1 : y.Kˣ →* ℂˣ).comp (weilReciprocityMap y)) (fun _ _ => rfl) (pow_mem g.2 n)).symm)
  rw [transfer_eq_one_of_trivial_on_normal₂ (M := ⊤) (fun _ _ => rfl) _ trivial, Units.val_one, one_mul] at a
  let η' : (Gal L).subgroupOf (Gal k) →* ℂˣ := η.comp (Subgroup.subgroupOfEquivOfLe (Gal_anti hk)).toMonoidHom
  have c1 : ∀ (g : (Gal L).subgroupOf (Gal k)) (g' : Gal L), ((g : Gal k) : G) = g' → η' g = η g' :=
    fun g g' e => congrArg η (Subtype.ext e)
  have hF : HasFiniteLevel₄ (MonoidHom.transfer η') := ⟨N, inferInstance, transfer_eq_one_of_trivial_on_normal₂ fun g hg => h1 _ hg⟩
  have := hV k L hk N inferInstance η η' h1 c1 x'.v (weilReciprocityMap x' ⟨g, x2.ge g.2⟩)
    (fun w => if e : y'.v = w then e ▸ un Fy.toRingHom b else 1) fun w hw f hf => by
      obtain rfl : y'.v = w := (mem_singleton.1 ((over_one hk ek (eL ▸ le_sup_right)).le hw)).symm
      obtain ⟨f₀, hf₀, -⟩ := F.ext x y l
      have := (F.ext x y' ⟨l.1.trans ly.1, rfl⟩).unique (isExt_comp l hf₀ y1) (isExt_comp (z := y') lx x1 hf)
      rw [dif_pos rfl, x3 g _ rfl]
      exact (congrArg Fy (e f₀ hf₀)).trans (RingHom.congr_fun this _)
  rw [over_one hk ek (eL ▸ le_sup_right), prod_singleton, dif_pos rfl] at this
  obtain ⟨w, rfl⟩ := rec_surj hc y b
  have e2 := ((lc_rec hc x' hF _).symm.trans this).trans ((congrArg (lc y' η) (y3 w ⟨w, y2.ge w.2⟩ rfl).symm).trans
    ((lc_rec hc y' ⟨N, inferInstance, h1⟩ _).trans (h2 w)))
  have := K η η' c1
  rw [a, show MonoidHom.transfer η' _ = χ (weilReciprocityMap y w) from e2] at this
  exact this.congr fun n => ind_glob l ek eL d2 (fun w _ => h2 w) (pow_mem g.2 n)
lemma exists_det_induced_local_eq_mul (hc : CFT) (hV : T.GlobalTransferIdeles) (l : x.IsLocalExtension y) (g : x.W) : ∃ c : ℂ, c ≠ 0 ∧ ∀ χ : y.Kˣ →* ℂˣ,
    Continuous χ → ∀ b, Up x y (weilReciprocityMap x g) b → Eig (fun n => induceCharacter x.W y.W (chQ y χ) (g ^ n)) (χ b * c) := by
  have := weilGroup_subgroupOf_finiteIndex l
  obtain ⟨c, c0, H⟩ := eig_ind x.W y.W g
  have H := H ((1 : y.Kˣ →* ℂˣ).comp (weilReciprocityMap y)) 1 fun _ _ _ => rfl
  rw [transfer_eq_one_of_trivial_on_normal₂ (M := ⊤) (fun _ _ => rfl) _ trivial, Units.val_one, one_mul] at H
  refine ⟨c, c0, fun χ hχ b e => ?_⟩
  obtain ⟨s, χ₀, N, fd, rfl, h⟩ := split_char hc hχ
  have := (det_induced_local_of_trivial_on_galois hc hV l g H fd h e).tw (d := y.W.relIndex x.W) (by simpa using inducedCharacter_one_eq_relIndex₂ l χ₀) (E.om x s (weilReciprocityMap x g))
  rw [MonoidHom.mul_apply, normCharacter_inclusion_eq_pow l e, Units.val_mul, Units.val_pow_eq_pow_val, mul_right_comm]
  refine this.congr fun n => ?_
  rw [E.character_mul_normQuasicharacter (rec' hc weil), E.induceCharacter_mul_norm l ((ch1 hc y _).2 ⟨χ₀, cont_of_lev hc h, rfl⟩), Pi.mul_apply]
  congr 1
  refine (map_pow (weilNormHom weil x s) g n).trans (congrArg (· ^ n) ?_)
  rw [coe_normCharacter_eq_cpow, ord_weilReciprocityMap hc]; simp [weilNormHom, nrm]
end ClassFieldsTheory.D
namespace ClassFieldsTheory
open D
theorem locVer (hc : CFT) (hV : T.GlobalTransferIdeles) : T.LocalTransferRelation := by
  intro x I _ m y χ χ' h e a b hb
  obtain ⟨g, rfl⟩ := rec_surj hc x a
  choose c c0 H using fun i => exists_det_induced_local_eq_mul hc hV (h i).1 g
  have := eig_rel (I := I ⊕ I) (Sum.elim m (-m))
    (F := Sum.elim (fun i n => induceCharacter x.W (y i).W (chQ (y i) (χ i)) (g ^ n))
      fun i n => induceCharacter x.W (y i).W (chQ (y i) (χ' i)) (g ^ n))
    (p := Sum.elim (fun i => χ i (b i) * c i) fun i => χ' i (b i) * c i)
    (Sum.rec (fun i => H i _ (h i).2.1 _ (hb i)) fun i => H i _ (h i).2.2 _ (hb i))
    (Sum.rec (fun i => mul_ne_zero (Units.ne_zero _) (c0 i)) fun i => mul_ne_zero (Units.ne_zero _) (c0 i))
    fun n => by
      have := congrFun e (g ^ n)
      simpa [mul_sub, sub_eq_add_neg, mul_add, sum_add_distrib] using this
  refine Units.ext ?_
  rw [Fintype.prod_sum_type, ← prod_mul_distrib] at this
  rw [Units.coe_prod, Units.val_one, ← this]
  refine prod_congr rfl fun i _ => ?_
  have := c0 i
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, zpow_neg, ← inv_zpow, ← mul_zpow,
    Units.val_zpow_eq_zpow_val, Units.val_div_eq_div_val]
  congr 1; field_simp
end ClassFieldsTheory
end
end
section
set_option autoImplicit false
open scoped NumberField Pointwise Classical Topology Valued
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Finset Filter MeasureTheory WithZero
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ClassFieldsTheory.D
lemma prod_exp {E J : Type} [CommRing E] (R : Subalgebra ℤ E) {t : E} (ht : t ∈ R) (s : Finset J) {a : J → E}
    (h : ∀ j, a j ∈ R) : ∃ c ∈ R, ∏ j ∈ s, (1 + t * a j) = 1 + t * ∑ j ∈ s, a j + t ^ 2 * c := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | insert j s hj ih =>
    obtain ⟨c, hc, e⟩ := ih
    refine ⟨c + a j * ∑ j ∈ s, a j + t * a j * c, add_mem (add_mem hc (mul_mem (h j) (sum_mem fun i _ => h i)))
      (mul_mem (mul_mem ht (h j)) hc), ?_⟩
    rw [prod_insert hj, sum_insert hj, e]; ring
lemma norm_exp {A B : Type} [Field A] [Field B] [CharZero A] [Algebra A B] [FiniteDimensional A B] {t : A} {y : B}
    (ht : IsIntegral ℤ t) (hy : IsIntegral ℤ y) : ∃ c : A, IsIntegral ℤ c ∧
    Algebra.norm A (1 + algebraMap A B t * y) - 1 - t * Algebra.trace A B y = t ^ 2 * c := by
  by_cases t0 : t = 0
  · exact ⟨0, isIntegral_zero, by simp [t0]⟩
  let E := AlgebraicClosure A
  obtain ⟨c, hc, e⟩ := prod_exp (integralClosure ℤ E) (t := algebraMap A E t) ht.algebraMap univ
    (a := fun σ : B →ₐ[A] E => σ y) fun σ => hy.map (σ.restrictScalars ℤ)
  refine ⟨(Algebra.norm A (1 + algebraMap A B t * y) - 1 - t * Algebra.trace A B y) / t ^ 2, ?_, by field_simp⟩
  rw [← isIntegral_algebraMap_iff (B := E)]
  convert (show IsIntegral ℤ c from hc)
  have : algebraMap A E t ≠ 0 := by simpa using t0
  simp only [map_div₀, map_sub, map_mul, map_pow, map_one, Algebra.norm_eq_prod_embeddings A E,
    trace_eq_sum_embeddings E, map_add, AlgHom.commutes, e]
  rw [div_eq_iff (pow_ne_zero _ this)]; ring
variable {x y : Pt}
lemma valued_nm_one_add_sub_tr_le (l : x.IsLocalExtension y) (r : ℕ) (z : y.K)
    (hz : Valued.v z ≤ exp (-((LocalInertiaGroup y.k x.P).relIndex (LocalInertiaGroup x.k x.P) * r : ℤ))) :
    Valued.v (x.nm y (1 + z) - 1 - x.tr y z) ≤ exp (-(2 * r : ℤ)) ∧ Valued.v (x.tr y z) ≤ exp (-(r : ℤ)) := by
  obtain ⟨f, hf⟩ := (F.liesOver_inclusion_of_le l).ex
  have ev := L.ex_val hf (L.val_e l)
  generalize (LocalInertiaGroup y.k x.P).relIndex (LocalInertiaGroup x.k x.P) = e at hz ev
  obtain ⟨π, hπ⟩ := x.v.intValuation_exists_uniformizer
  obtain ⟨t, t1, t2⟩ : ∃ t : x.K, IsIntegral ℤ t ∧ Valued.v t = exp (-(r : ℤ)) :=
    ⟨algebraMap x.k _ π ^ r, π.isIntegral_coe.algebraMap.pow _, by
      rw [map_pow, val_alg, show x.v.valuation x.k π = _ from (x.v.valuation_of_algebraMap π).trans hπ,
        ← WithZero.exp_nsmul]; simp⟩
  have t3 : Valued.v (f t) = exp (-(e * r : ℤ)) := by rw [ev, t2, ← WithZero.exp_nsmul]; simp
  have t0 : f t ≠ 0 := fun h => by rw [h, map_zero] at t3; exact exp_ne_zero t3.symm
  obtain ⟨u, rfl⟩ : ∃ u, z = f t * u := ⟨z / f t, by field_simp⟩
  have hu : Valued.v u ≤ 1 := by
    rw [map_mul, t3] at hz; exact (mul_le_iff_le_one_right exp_pos).1 hz
  rw [localNorm_eq₂ l.1 hf, tr_eq l.1 hf]
  let _ := f.toAlgebra
  have := hf.fin
  have : CharZero x.K := algebraRat.charZero _
  have e1 : ∀ u, Algebra.trace x.K y.K (f t * u) = t * Algebra.trace x.K y.K u := fun u =>
    (congrArg _ (Algebra.smul_def t u).symm).trans (map_smul _ t u)
  rw [e1]
  constructor
  · refine int_dense (p := {u | Valued.v (Algebra.norm x.K (1 + f t * u) - 1 - t * Algebra.trace x.K y.K u) ≤ _})
      ((closed_le x.v _).preimage (((hf.continuous_completion_norm₂.comp (by fun_prop)).sub continuous_const).sub
        (continuous_const.mul hf.tr_cont))) (fun a => ?_) hu
    obtain ⟨c, c1, c2⟩ := norm_exp (t := t) (by convert t1; exact Subsingleton.elim _ _) (y := algebraMap y.k y.K a)
      (by convert (a.isIntegral_coe.algebraMap : IsIntegral ℤ (algebraMap y.k y.K a)); exact Subsingleton.elim _ _)
    refine (congrArg Valued.v c2).trans_le ?_
    rw [map_mul, map_pow, t2, ← WithZero.exp_nsmul]
    exact (mul_le_of_le_one_right' (int_le (by convert c1; exact Subsingleton.elim _ _))).trans (by simp)
  · rw [map_mul, t2]; exact mul_le_of_le_one_right' (hf.tr_int hu)
lemma tr_div (l : x.IsLocalExtension y) {a b} (e : Up x y a b) (z : y.K) : x.tr y (z / b) = x.tr y z / a := by
  obtain ⟨f, hf⟩ := (F.liesOver_inclusion_of_le l).ex
  rw [tr_eq l.1 hf, tr_eq l.1 hf, e f ((isExt_iff l.1).2 hf)]
  let _ := f.toAlgebra
  rw [div_eq_inv_mul, div_eq_inv_mul, ← map_inv₀]
  exact (congrArg _ (Algebra.smul_def _ z).symm).trans (map_smul _ _ z)
lemma localNorm_mem_integerUnits (l : x.IsLocalExtension y) {a : x.Kˣ} {b : y.Kˣ} (e : (a : x.K) = x.nm y b) (h : b ∈ CompletionUnits y.v) : a ∈ CompletionUnits x.v := by
  obtain ⟨f, hf⟩ := (F.liesOver_inclusion_of_le l).ex
  rw [mem_completionUnits_iff_valued, e, localNorm_eq₂ l.1 hf]; exact hf.completion_norm_unit (mem_completionUnits_iff_valued.1 h)
lemma conductorExponent_psi_nonneg (x : Pt) : 0 ≤ nPsi x (psi x) := (trivial_iff_le_conductor x (psi_good x) 0).1 (psi_std x).1
lemma ep_mul_om_eq_om_mul_ep {χ : x.Kˣ →* ℂˣ} {γ : x.Kˣ} (h : od γ = cond x χ + nPsi x (psi x)) (s) :
    ep x (χ * E.om x s) = E.om x s γ * ep x χ := by
  rw [ep, E.tate_mul_normQuasicharacter, coe_normCharacter_eq_cpow, mul_comm, h, ← Real.rpow_intCast, ← Complex.ofReal_natCast,
    ← Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg _)]
  simp
lemma exists_principalUnit_sub_one_eq {n : ℤ} (hn : n < 0) {z : x.K} (hz : Valued.v z ≤ exp n) : ∃ u ∈ PrincipalUnits₅ x.v n, (u : x.K) - 1 = z := by
  have : Valued.v (1 + z) = 1 := Valuation.map_one_add_of_lt _ (hz.trans_lt (exp_lt_exp.2 hn))
  exact ⟨Units.mk0 (1 + z) fun e => by simp [e] at this, ⟨this, by simpa using hz⟩, by simp⟩
lemma v_div {z : x.K} {γ : x.Kˣ} {n : ℤ} : Valued.v (z / γ) ≤ exp n ↔ Valued.v z ≤ exp (n - od γ) := by
  rw [map_div₀, completion_valued_eq_exp_neg_ord₂, div_le_iff₀ exp_pos, ← exp_add, sub_eq_add_neg]
lemma st2 (hS : T.Stab) {χ β : x.Kˣ →* ℂˣ} (hχ : Continuous χ) (hβ : Continuous β) {γ : x.Kˣ} {R : ℤ} (R0 : 0 < R)
    (h : ∀ u ∈ PrincipalUnits₅ x.v (-R), (β u : ℂ) = psi x ((u - 1) / γ))
    (h1 : R + cond x χ + 1 ≤ od γ - nPsi x (psi x)) (h2 : 2 * cond x χ + 2 ≤ od γ - nPsi x (psi x)) (s) :
    ep x (χ * β * E.om x s) = χ γ * E.om x s γ * ep x β := by
  have np := trivial_iff_le_conductor x (psi_good x)
  have c1 : (cond x β : ℤ) = od γ - nPsi x (psi x) := by
    refine le_antisymm ?_ (not_lt.1 fun lt => ?_)
    · obtain ⟨B, hB⟩ := Int.eq_ofNat_of_zero_le (a := od γ - nPsi x (psi x)) (by omega)
      rw [hB, Nat.cast_le]
      refine cond_le fun u hu => Units.ext ((h u (principalUnits_mono (by omega) hu)).trans ?_)
      rw [np _ |>.2 le_rfl _ (v_div.2 (hu.2.trans (exp_le_exp.2 (by omega))))]; rfl
    · refine absurd ((np (nPsi x (psi x) + 1)).1 fun z hz => ?_) (by omega)
      obtain ⟨u, hu, e⟩ := exists_principalUnit_sub_one_eq (n := nPsi x (psi x) + 1 - od γ) (by omega) (z := z * (γ : x.K))
        (v_div.1 (by simpa using hz))
      have := h u (principalUnits_mono (by omega) hu)
      rw [cond_spec hβ u (principalUnits_mono (by omega) hu), e] at this
      exact Circle.ext (by simpa using this.symm)
  obtain ⟨⟨δ, hδ⟩, H⟩ := hS x _ _ β (psi_good x) (psi'.sd x _ (psi_good x)).1 hβ (by omega)
  obtain ⟨d1, d2⟩ := H δ hδ
  obtain ⟨d2, d3⟩ := d2 χ hχ (by omega)
  have e : χ δ = χ γ := by
    rw [← div_eq_one, ← map_div]
    have o : od (δ / γ) = 0 := by rw [div_eq_mul_inv, completion_ord_mul, ← zpow_neg_one, completion_ord_zpow]; omega
    refine cond_spec hχ _ ⟨mem_completionUnits_iff_valued.1 o, ?_⟩
    by_cases e : δ / γ = 1
    · simp [e]
    let w : x.Kˣ := Units.mk0 (((δ / γ : x.Kˣ) : x.K) - 1) fun h => e (Units.ext (sub_eq_zero.1 h))
    obtain ⟨R', r1, r2, r3⟩ : ∃ R' : ℤ, R ≤ R' ∧ cond x β ≤ 2 * R' ∧ R' + cond x χ ≤ cond x β :=
      ⟨max R ((cond x β + 1) / 2), by omega, by omega, by omega⟩
    have := (np (od δ - od w - R')).1 fun z hz => by
      obtain ⟨u, hu, e⟩ := exists_principalUnit_sub_one_eq (n := -R') (by omega) (z := z * (δ : x.K) / (w : x.K)) (v_div.2 (by
        rw [map_mul, completion_valued_eq_exp_neg_ord₂ δ]
        refine (mul_le_mul_left hz _).trans ?_
        rw [← WithZero.exp_add]; exact exp_le_exp.2 (by omega)))
      have a := (h u (principalUnits_mono (by omega) hu)).symm.trans (hδ u (by
        refine (pow_le_pow_left' hu.2 2).trans ?_
        rw [← WithZero.exp_nsmul]; exact exp_le_exp.2 (by simp; omega)))
      have b : z = (u - 1) / γ - (u - 1) / δ := by
        have := w.ne_zero
        rw [e, ← mul_one z]; simp only [w, Units.val_mk0, Units.val_div_eq_div_val] at this ⊢
        have g := γ.ne_zero
        have d := δ.ne_zero
        have : (δ : x.K) - γ ≠ 0 := fun h => this (by rw [sub_eq_zero.1 h, div_self g, sub_self])
        field_simp
      rw [b, AddChar.map_sub_eq_div, Circle.ext a, div_self']
    exact (completion_valued_eq_exp_neg_ord₂ w).trans_le (exp_le_exp.2 (by omega))
  rw [ep_mul_om_eq_om_mul_ep (γ := γ) (by omega), ep, d3, e]; ring
lemma st_S (hS : T.Stab) (l : x.IsLocalExtension y) {α : x.Kˣ →* ℂˣ} {χ β : y.Kˣ →* ℂˣ} (hχ : Continuous χ) (hβ : Continuous β)
    (n : ∀ (a : x.Kˣ) (b : y.Kˣ), (a : x.K) = x.nm y b → β b = α a) {γ : x.Kˣ}
    (h : ∀ u : x.Kˣ, Valued.v ((u : x.K) - 1) ^ 2 ≤ exp (-(cond x α : ℤ)) → (α u : ℂ) = psi x ((u - 1) / γ))
    (h0 : od γ = cond x α + nPsi x (psi x)) (h1 : 2 * (cond y χ + 1 + nPsi y (psi y)) ≤ cond x α) {γ'}
    (u : Up x y γ γ') (s) : ep y (χ * β * E.om y s) = χ γ' * E.om y s γ' * ep y β := by
  have o := order_eq_ramificationIndex_mul l u
  have est := valued_nm_one_add_sub_tr_le l ((cond x α + 1) / 2)
  have e0 : (LocalInertiaGroup y.k x.P).relIndex (LocalInertiaGroup x.k x.P) ≠ 0 := by
    obtain ⟨-, f, -, -, -, a, b⟩ := weil.sub x y l
    rw [← l.2] at b
    exact left_ne_zero_of_mul (b.symm.trans_ne a.1)
  generalize (LocalInertiaGroup y.k x.P).relIndex (LocalInertiaGroup x.k x.P) = e at o est e0
  have n1 := conductorExponent_psi_nonneg x
  have n2 := conductorExponent_psi_nonneg y
  generalize hr : (cond x α + 1) / 2 = r at est
  have e1 : (1 : ℤ) ≤ e := by omega
  refine st2 hS hχ hβ (R := e * r) (mul_pos (by omega) (by omega)) (fun b hb => ?_) ?_ ?_ s
  · obtain ⟨N, hN⟩ := exists_localNorm_hom l
    obtain ⟨a1, a2⟩ := est _ hb.2
    rw [add_sub_cancel, ← hN] at a1
    have a3 : Valued.v ((N b : x.K) - 1) ≤ exp (-(r : ℤ)) := by
      rw [← sub_add_cancel (_ - 1) (x.tr y (b - 1))]
      exact Valuation.map_add_le _ (a1.trans (exp_le_exp.2 (by omega))) a2
    rw [n _ _ (hN b), h _ ((pow_le_pow_left' a3 2).trans (by
      rw [← WithZero.exp_nsmul]; exact exp_le_exp.2 (by simp; omega))), psi_tr l, tr_div l u,
      ← sub_add_cancel ((N b : x.K) - 1) (x.tr y (b - 1)), add_div, AddChar.map_add_eq_mul,
      (trivial_iff_le_conductor x (psi_good x) _).2 le_rfl _ (v_div.2 (a1.trans (exp_le_exp.2 (by omega)))), one_mul]
  · rw [o, h0]; nlinarith [mul_le_mul_of_nonneg_right e1 (show (0 : ℤ) ≤ cond x α - r + nPsi x (psi x) by omega),
      show (cond y χ + 1 + nPsi y (psi y) : ℤ) ≤ cond x α - r by omega]
  · rw [o, h0]; nlinarith [mul_le_mul_of_nonneg_right e1 (show (0 : ℤ) ≤ cond x α + nPsi x (psi x) by omega)]
lemma st_T (hc : CFT) (l : x.IsLocalExtension y) (i : LocalInertiaGroup x.k x.P ≤ Gal y.k) {α : x.Kˣ →* ℂˣ} {χ β : y.Kˣ →* ℂˣ}
    (hα : Continuous α) (hχ : ∀ u ∈ CompletionUnits y.v, χ u = 1) (hβ : Continuous β)
    (n : ∀ (a : x.Kˣ) (b : y.Kˣ), (a : x.K) = x.nm y b → β b = α a) {γ : x.Kˣ}
    (h : cond x α ≤ 1) (h0 : od γ = cond x α) (h1 : nPsi y (psi y) = 0) {γ'}
    (u : Up x y γ γ') (s) : ep y (χ * β * E.om y s) = χ γ' * E.om y s γ' * ep y β := by
  obtain ⟨N, hN⟩ := exists_localNorm_hom l
  have c : cond y β = cond x α := by
    have a : cond y β ≤ 1 := cond_le fun b hb => by
      have est := valued_nm_one_add_sub_tr_le l 1 (b - 1)
      rw [Subgroup.relIndex_eq_one.2 (show LocalInertiaGroup x.k x.P ≤ LocalInertiaGroup y.k x.P from fun g hg => ⟨hg.1, i hg⟩)] at est
      obtain ⟨a1, a2⟩ := est (by simpa using hb.2)
      rw [add_sub_cancel, ← hN] at a1
      refine (n _ _ (hN b)).trans (cond_spec hα _ (principalUnits_mono (m := -1) (by omega)
        ⟨mem_completionUnits_iff_valued.1 (localNorm_mem_integerUnits l (hN b) (mem_completionUnits_iff_valued.2 hb.1)), ?_⟩))
      rw [← sub_add_cancel (_ - 1) (x.tr y (b - 1))]
      exact Valuation.map_add_le _ (a1.trans (exp_le_exp.2 (by omega))) a2
    have b : cond y β = 0 ↔ cond x α = 0 := by
      rw [cond_zero hα, cond_zero hβ]
      refine ⟨fun H a ha => ?_, fun H b hb => (n _ _ (hN b)).trans (H _ (localNorm_mem_integerUnits l (hN b) hb))⟩
      obtain ⟨w, rfl⟩ := rec_surj hc x a
      have w1 := (deg_eq_zero w.2).1 (neg_eq_zero.1 ((ord_weilReciprocityMap hc x w).symm.trans ha))
      have w2 : (w : G) ∈ LocalInertiaGroup y.k y.P := ⟨l.2 ▸ w1.1, i w1⟩
      refine (n _ _ (rec_norm hc x y l w ⟨w, localInertiaGroup_le_weilGroup w2⟩ rfl)).symm.trans (H _ ?_)
      rw [mem_completionUnits_iff_ord, ord_weilReciprocityMap hc, deg_eq_zero_of_mem_localInertiaGroup w2, neg_zero]
    omega
  obtain ⟨π, hπ⟩ := ex_pi y.v
  obtain ⟨t, ht⟩ := exists_normCharacter_eq_zpow y (χ π)
  obtain rfl : χ = E.om y t := MonoidHom.ext fun a => (unr_val hχ hπ a).trans (ht a).symm
  have o : od γ' = cond y β + nPsi y (psi y) := by rw [order_eq_of_unramified l u i, h0, h1, c, add_zero]
  rw [mul_comm _ β, ep_mul_om_eq_om_mul_ep (γ := γ') (by rw [E.conductor_mul_normQuasicharacter]; exact o), ep_mul_om_eq_om_mul_ep o]; ring
end ClassFieldsTheory.D
end
end
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory.D IsDedekindDomain NumberField Finset
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ClassFieldsTheory.G
def IsArtinCharacter (k : Fld) (n : ℕ) (θ : G → ℂ) : Prop := ∃ (ρ : Gal k →* Mat n ℂ) (N : Fld),
  FiniteDimensional ℚ N ∧ (∀ g : Gal k, (g : G) ∈ Gal N → ρ g = 1) ∧ θ = ch ρ
lemma IsArtinCharacter.dual {k n θ} (h : IsArtinCharacter k n θ) : IsArtinCharacter k n fun g => θ g⁻¹ := by
  obtain ⟨ρ, N, fd, h, rfl⟩ := h
  refine ⟨dualMatrixRep₅ ρ, N, fd, fun g hg => ?_, ?_⟩
  · show (ρ g⁻¹).transpose = 1
    rw [h g⁻¹ (inv_mem hg), Matrix.transpose_one]
  · rw [ch, ← subgroupExtendByZero_inv]; unfold ch; congr 1
structure Dat (k : Fld) [NumberField k] (n : ℕ) (θ : G → ℂ) where
  J : Type
  [fin : Fintype J]
  m : J → ℤ
  L : J → Fld
  [nf : ∀ j, NumberField (L j)]
  h : ∀ j, k ≤ L j
  χ : ∀ j, Gal (L j) →* ℂˣ
  fl : ∀ j, HasFiniteLevel₄ (χ j)
  rel : ∀ g ∈ Gal k, θ g = ∑ j, (m j : ℂ) * induceCharacter (Gal k) (Gal (L j)) (th (χ j)) g
  prodBalance : ∀ F : (L : Fld) → [NumberField L] → k ≤ L → ℂ, (∀ (L : Fld) [NumberField L] h, F L h ≠ 0) →
    ∏ j, F (L j) (h j) ^ m j = F k le_rfl ^ n
  weighted_sum_balance : ∀ F : (L : Fld) → [NumberField L] → ℤ, ∑ j, m j * F (L j) = n * F k
attribute [instance] Dat.fin Dat.nf
variable {k : Fld} [NumberField k] {n : ℕ} {θ : G → ℂ}
lemma fi (k L : Fld) [NumberField L] : ((Gal L).subgroupOf (Gal k)).FiniteIndex :=
  have := gal_fi (N := L) inferInstance; inferInstance
lemma th_inv {H : Subgroup G} (χ : H →* ℂˣ) (g) : th χ⁻¹ g = th χ g⁻¹ := by
  by_cases h : g ∈ H
  · rw [th_mem _ h, th_mem _ (inv_mem h), MonoidHom.inv_apply, ← map_inv]; rfl
  · rw [th_not _ h, th_not _ (mt inv_mem_iff.1 h)]
def Dat.dual (D : Dat k n θ) : Dat k n fun g => θ g⁻¹ :=
  { D with
    χ := fun j => (D.χ j)⁻¹
    fl := fun j => (D.fl j).inv
    rel := fun g hg => (D.rel _ (inv_mem hg)).trans (sum_congr rfl fun j _ => by
      obtain ⟨T, _, r, H⟩ := exists_reps _ _ (fi k (D.L j))
      rw [ind_th _ H hg, ind_th _ H (inv_mem hg)]
      simp only [th_inv, mul_inv_rev, inv_inv, mul_assoc]) }
lemma exists_sub {N : Fld} (hN : FiniteDimensional ℚ N) (H : Subgroup G) (h1 : H ≤ Gal k) (h2 : Gal N ≤ H) :
    ∃ L : Fld, NumberField L ∧ k ≤ L ∧ Gal L = H := by
  have ho : IsOpen (H : Set G) := Subgroup.isOpen_mono h2 (isOpen_Gal N)
  let k' : Fld := IntermediateField.fixedField H
  have e : Gal k' = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, Subgroup.isClosed_of_isOpen _ ho⟩
  have l1 : k' ≤ N := fun z hz => mem_of_fixed fun g hg => mem_Gal.1 (e.ge (h2 hg)) z hz
  have fd : FiniteDimensional ℚ k' := FiniteDimensional.of_injective (IntermediateField.inclusion l1).toLinearMap
    (IntermediateField.inclusion_injective l1)
  exact ⟨k', { to_finiteDimensional := fd }, fun z hz => mem_of_fixed fun g hg => mem_Gal.1 (h1 (e.le hg)) z hz, e⟩
lemma ind_quot {S V : Subgroup G} {Γ : Type} [Group Γ] [Finite Γ] {j : S →* Γ} (js : Function.Surjective j)
    {H : Subgroup Γ} (hj : ∀ g : S, (g : G) ∈ V ↔ j g ∈ H) (χ : H →* ℂˣ) (c : V →* ℂˣ)
    (hc : ∀ (g : S) a b, c ⟨g, a⟩ = χ ⟨j g, b⟩) (g : S) : induceCharacter S V (th c) g = SymmetricPowerDeduction.indChar H χ (j g) := by
  choose r hr using fun t : Γ ⧸ H => js t.out
  have : Fintype (Γ ⧸ H) := Fintype.ofFinite _
  have R : Reps S V fun t => (r t : G) := ⟨fun t => (r t).2, fun s hs => ⟨j ⟨s, hs⟩,
    (hj ((r _)⁻¹ * ⟨s, hs⟩)).2 (by
      rw [map_mul, map_inv, hr]; exact QuotientGroup.eq.1 (Quotient.out_eq _))⟩, fun t t' e => by
    have := (hj ((r t)⁻¹ * r t')).1 e
    rw [map_mul, map_inv, hr, hr, ← QuotientGroup.eq] at this
    simpa using this⟩
  rw [ind_th c R g.2, SymmetricPowerDeduction.indChar, finsum_eq_sum_of_fintype]
  refine sum_congr rfl fun t _ => ?_
  have e2 : t.out⁻¹ * j g * t.out = j ((r t)⁻¹ * g * r t) := by rw [map_mul, map_mul, map_inv, hr]
  have e3 : (r t : G)⁻¹ * g * r t = (((r t)⁻¹ * g * r t : S) : G) := by simp
  rw [e3]
  generalize (r t)⁻¹ * g * r t = u at e2
  generalize t.out⁻¹ * j g * t.out = u' at e2
  subst e2
  split_ifs with h3
  · rw [th_mem _ ((hj u).2 h3), hc]
  · rw [th_not _ (mt (hj u).1 h3)]
lemma reps_self (S : Subgroup G) : Reps S S fun _ : Unit => 1 :=
  ⟨fun _ => one_mem _, fun s hs => ⟨(), by simpa⟩, fun _ _ _ => rfl⟩
theorem ex_dat (hB : T.Brauer0) (h : IsArtinCharacter k n θ) : Nonempty (Dat k n θ) := by
  obtain ⟨ρ, N₀, h0, h, rfl⟩ := h
  obtain ⟨N, hN, hn, l1, l2⟩ := exists_normal_gal_le_gal h0 (inferInstance : FiniteDimensional ℚ k)
  have := gal_fi hN
  let U := (Gal N).subgroupOf (Gal k)
  let ρ' : Gal k ⧸ U →* Mat n ℂ := QuotientGroup.lift U ρ fun g hg => h g (l1 hg)
  obtain ⟨I, _, m, H, χ, e⟩ := hB (Gal k ⧸ U) n ρ'
  choose L nf y1 y2 using fun i => exists_sub hN (((H i).comap (QuotientGroup.mk' U)).map (Gal k).subtype)
    (Subgroup.map_subtype_le _) fun g hg => ⟨⟨g, l2 hg⟩, by
      have : (QuotientGroup.mk' U) ⟨g, l2 hg⟩ = 1 := (QuotientGroup.eq_one_iff _).2 hg
      exact Subgroup.mem_comap.2 (this ▸ one_mem _), rfl⟩
  have hj : ∀ i (g : Gal k), (g : G) ∈ Gal (L i) ↔ QuotientGroup.mk' U g ∈ H i := fun i g => by
    rw [y2]
    exact ⟨fun ⟨a, b, c⟩ => (Subtype.ext c : a = g) ▸ b, fun a => ⟨_, a, rfl⟩⟩
  let c : ∀ i, Gal (L i) →* ℂˣ := fun i => (χ i).comp
    (((QuotientGroup.mk' U).comp (Subgroup.inclusion (Gal_anti (y1 i)))).codRestrict _ fun g => (hj i _).1 g.2)
  have hc : ∀ i, HasFiniteLevel₄ (c i) := fun i => ⟨N, hN, fun g b =>
    (congrArg (χ i) (Subtype.ext ((QuotientGroup.eq_one_iff (N := U) ⟨g, Gal_anti (y1 i) g.2⟩).2 b))).trans (map_one _)⟩
  refine ⟨@Dat.mk _ _ _ _ (Option (I ⊕ I)) inferInstance (fun j => j.elim n (Sum.elim m fun i => -m i))
    (fun j => j.elim k (Sum.elim L L)) ?_ ?_ (fun j => match j with
      | none => 1
      | some (.inl i) => c i
      | some (.inr i) => 1) ?_ (fun g hg => ?_) (fun F hF => ?_) fun F => ?_⟩
  · rintro (_ | i | i); exacts [inferInstanceAs (NumberField k), nf i, nf i]
  · rintro (_ | i | i); exacts [le_rfl, y1 i, y1 i]
  · rintro (_ | i | i); exacts [hasFiniteLevel_one₂, hc i, hasFiniteLevel_one₂]
  · have a := fun i => ind_quot (QuotientGroup.mk'_surjective U) (hj i) (χ i) (c i) (fun _ _ _ => rfl) ⟨g, hg⟩
    have b := fun i => ind_quot (QuotientGroup.mk'_surjective U) (hj i) 1 1 (fun _ _ _ => rfl) ⟨g, hg⟩
    have d := ind_th (1 : Gal k →* ℂˣ) (reps_self _) hg
    have e' := e (QuotientGroup.mk' U ⟨g, hg⟩)
    simp only [← a, ← b, mul_sub, sum_sub_distrib] at e'
    simp only [inv_one, one_mul, mul_one, th_mem _ hg] at d
    simp only [Fintype.sum_option, Fintype.sum_sum_type, Option.elim, Sum.elim_inl, Sum.elim_inr, d,
      Int.cast_neg, neg_mul, sum_neg_distrib, ← sub_eq_add_neg, e']
    rw [ch, subgroupExtendByZero_of_mem₂ _ hg]; simp [ρ']
  · simp only [Fintype.prod_option, Fintype.prod_sum_type, Option.elim, Sum.elim_inl, Sum.elim_inr,
      ← prod_mul_distrib, zpow_neg]
    rw [prod_eq_one fun i _ => mul_inv_cancel₀ (zpow_ne_zero _ (hF _ _))]; simp
  · simp [Fintype.sum_option]
end ClassFieldsTheory.G
end
end
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory.D IsDedekindDomain NumberField Finset SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ClassFieldsTheory.G
variable {x : Pt} {n : ℕ} {θ : G → ℂ}
def P0 (x : Pt) (θ : G → ℂ) : Par x := ((boundedConstituents x.k x.P θ).map fun c => (c, 0)).map fun c => (c, 0)
lemma parC_eq (h : IsSmoothCharacterBounded True x.k x.P n θ) : parameterOfCharacter x θ = P0 x θ := Z_inj weil x (by
  funext t g
  refine (invariant_parameterOfCharacter weil x h t g).trans (Eq.trans ?_ (invariant_boundedConstituents x h 0 0 t g).symm)
  simp [nrm])
lemma IsArtinCharacter.isB (h : IsArtinCharacter x.k n θ) : IsSmoothCharacterBounded True x.k x.P n (restrictConjCharacter x.W 1 θ) := by
  obtain ⟨ρ, N, fd, h, rfl⟩ := h
  have := gal_fi fd
  refine ⟨ρ.comp (Subgroup.inclusion (weilGroup_le_galoisGroup₂ x)), ⟨N, fd, fun g _ b => h _ b⟩,
    fun _ => bdd_fin ((Gal N).subgroupOf _) fun g b => h _ b, funext fun g => ?_⟩
  by_cases hg : g ∈ x.W
  · simp [restrictConjCharacter_of_mem hg, ch, subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ (weilGroup_le_galoisGroup₂ x hg)]; rfl
  · rw [restrictConjCharacter_of_not_mem hg, ch, subgroupExtendByZero_of_not_mem _ hg]
lemma unr_all (h : IsSmoothCharacterBounded True x.k x.P n θ) (e : ∀ g ∈ LocalInertiaGroup x.k x.P, θ g = n) : ∀ c ∈ boundedConstituents x.k x.P θ, IsUnramifiedIrreducible c := by
  have d := h.sum_boundedConstituents
  generalize boundedConstituents x.k x.P θ = M at d
  choose N₀ a b using fun c : BoundedIrreducibleWeilCharacter x.k x.P => c.avg weil
  obtain ⟨N, fd, hn, l⟩ := exists_big (fun c : M.toFinset => N₀ c) fun c => a c
  have := gal_fi fd
  obtain ⟨T, _, r, H⟩ := exists_reps (LocalInertiaGroup x.k x.P) (Gal N) inferInstance
  have T0 : (Fintype.card T : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨(H.ex 1 (one_mem _)).choose⟩).ne'
  choose m m0 m1 using fun c : BoundedIrreducibleWeilCharacter x.k x.P => c.isB (b := False)
  have k1 : ∑ t, θ (1 * r t) = (M.map fun c => if IsUnramifiedIrreducible c then Fintype.card T * (m c : ℂ) else 0).sum := by
    simp only [← d, multiset_map_sum_apply₃]
    rw [← Multiset.sum_map_sum]
    refine congrArg _ (Multiset.map_congr rfl fun c hc => ?_)
    rw [(b c N hn (l ⟨c, Multiset.mem_toFinset.2 hc⟩)).2 T r H 1 (one_mem _), (m1 c).one]
  have k2 : ∑ t, θ (1 * r t) = (M.map fun c => Fintype.card T * (m c : ℂ)).sum := by
    rw [Multiset.sum_map_mul_left, sum_congr rfl fun t _ => e _ (by simpa using H.mem t), ← h.one, ← d, multiset_map_sum_apply₃]
    simp [fun c => (m1 c).one]
  have k3 : (((M.map fun c => if IsUnramifiedIrreducible c then 0 else Fintype.card T * m c).sum : ℕ) : ℂ) = 0 := by
    rw [← sub_self (∑ t, θ (1 * r t))]
    nth_rw 2 [k1]
    rw [k2, ← Multiset.sum_map_sub, Nat.cast_multiset_sum, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun c _ => ?_)
    by_cases u : IsUnramifiedIrreducible c <;> simp [u]
  intro c hc
  by_contra u
  have := Multiset.sum_eq_zero_iff.1 (Nat.cast_eq_zero.1 k3) _ (Multiset.mem_map_of_mem _ hc)
  simp only [u, if_false, mul_eq_zero, (m0 c).ne', or_false] at this
  exact T0 (Nat.cast_eq_zero.2 this)
lemma IsArtinCharacter.unr {k : Fld} [NumberField k] (h : IsArtinCharacter k n θ) : ∃ S : Finset (Pl k), ∀ v ∉ S,
    ∀ c ∈ boundedConstituents k (ptV k v).P (restrictConjCharacter (ptV k v).W 1 θ), IsUnramifiedIrreducible c := by
  obtain ⟨ρ, N, fd, h1, e⟩ := id h
  obtain ⟨S, hS⟩ := ae_unr k N
  have : ∀ x : Pt, ∀ g ∈ LocalInertiaGroup x.k x.P, g ∈ Gal k → g ∈ Gal N → restrictConjCharacter x.W 1 θ g = n := fun x g hg a b => by
    rw [restrictConjCharacter_of_mem (localInertiaGroup_le_weilGroup hg), e, inv_one, one_mul, mul_one, ch, subgroupExtendByZero_of_mem₂ _ a, h1 _ b]
    simp
  exact ⟨S, fun v hv => unr_all (x := ptV k v) (IsArtinCharacter.isB (x := ptV k v) h) fun g hg =>
    this _ g hg hg.2 (hS v hv _ (ptV k v).ov hg.1)⟩

def Ep (x : Pt) (s : ℂ) (θ : G → ℂ) : ℂ := standardEpsilon x (θ * nrm x.k x.P s)
variable (hD : DeligneEpsilonExistsUnique₂) {s : ℂ}
include hD
lemma Ep_ne_zero_of_Ch (h : E.Ch x θ) : Ep x s θ ≠ 0 :=
  E.e_ne hD (psi'.std x).2 (psi'.sd x _ (psi'.std x).2).1 (h.tw s)
lemma Ep_sum_eq_prod {ι : Type} (S : Finset ι) {θ : ι → G → ℂ} (h : ∀ i ∈ S, E.Ch x (θ i)) :
    Ep x s (∑ i ∈ S, θ i) = ∏ i ∈ S, Ep x s (θ i) := by
  rw [Ep, sum_mul]
  exact E.e_sum hD (psi'.std x).2 (psi'.sd x _ (psi'.std x).2).1 _ fun i hi => (h i hi).tw s
lemma twistedEpsilonFactor_add {θ'} (h : E.Ch x θ) (h' : E.Ch x θ') : Ep x s (θ + θ') = Ep x s θ * Ep x s θ' := by
  rw [Ep, add_mul]
  exact E.e_add hD (psi'.std x).2 (psi'.sd x _ (psi'.std x).2).1 (h.tw s) (h'.tw s)
lemma Ch_nsmul_and_Ep_nsmul_eq_pow (h : E.Ch x θ) (a : ℕ) : E.Ch x (a • θ) ∧ Ep x s (a • θ) = Ep x s θ ^ a := by
  have := Ep_sum_eq_prod hD (s := s) (range a) fun _ _ => h
  have b := E.Ch.sum (range a) fun _ _ => h
  simp only [sum_const, card_range, prod_const] at this b
  exact ⟨b, this⟩
lemma twistedEpsilonFactor_eq_prod_zpow {J : Type} [Fintype J] (m : J → ℤ) {η : J → G → ℂ} (h : E.Ch x θ) (h' : ∀ j, E.Ch x (η j))
    (e : ∀ g, θ g = ∑ j, (m j : ℂ) * η j g) : Ep x s θ = ∏ j, Ep x s (η j) ^ m j := by
  have a : θ + ∑ j, (-m j).toNat • η j = ∑ j, (m j).toNat • η j := funext fun g => by
    simp only [Pi.add_apply, Finset.sum_apply, e, ← sum_add_distrib, Pi.smul_apply]
    simp only [nsmul_eq_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [← add_mul]; congr 1
    exact_mod_cast (show m j + (-m j).toNat = (m j).toNat by omega)
  have b := congrArg (Ep x s) a
  rw [twistedEpsilonFactor_add hD h (E.Ch.sum _ fun j _ => (Ch_nsmul_and_Ep_nsmul_eq_pow hD (s := s) (h' j) _).1),
    Ep_sum_eq_prod hD _ fun j _ => (Ch_nsmul_and_Ep_nsmul_eq_pow hD (s := s) (h' j) _).1, Ep_sum_eq_prod hD _ fun j _ => (Ch_nsmul_and_Ep_nsmul_eq_pow hD (s := s) (h' j) _).1] at b
  simp only [fun j a => (Ch_nsmul_and_Ep_nsmul_eq_pow hD (s := s) (h' j) a).2] at b
  rw [eq_div_of_mul_eq (prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (Ep_ne_zero_of_Ch hD (h' j))) b, ← prod_div_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (Ep_ne_zero_of_Ch hD (h' j)), Int.toNat_sub_toNat_neg]
omit hD in
lemma epsilon_irreducible_eq_twistedEpsilonFactor (c : BoundedIrreducibleWeilCharacter x.k x.P) : (locOf x).eps (c, 0) (s + (0 : ℝ)) = Ep x s c.1 := by
  simp [locOf, indecomposableEpsilon, seg, Ep, standardEpsilon]
lemma epsilon_parameter_eq_twistedEpsilonFactor (h : IsSmoothCharacterBounded True x.k x.P n θ) : parameterEpsilon (P0 x θ) s = Ep x s θ := by
  have := (E.eps0_multiset_sum hD (psi'.std x).2 (psi'.sd x _ (psi'.std x).2).1 (boundedConstituents x.k x.P θ)
    fun c => (E.ch_of_irreducible c).tw s).2
  rw [Multiset.sum_map_mul_right, h.sum_boundedConstituents] at this
  simp only [parameterEpsilon, P0, Multiset.map_map, Function.comp_def, epsilon_irreducible_eq_twistedEpsilonFactor]
  exact this.symm
variable {k L : Fld} [NumberField k] [NumberField L]
omit hD in
lemma exists_isB_pc (h : k ≤ L) {v w} (hw : w ∈ placesOver₅ h v) {χ : Gal L →* ℂˣ} (hχ : HasFiniteLevel₄ χ) :
    ∃ n, IsSmoothCharacterBounded True (ptV k v).k (ptV k v).P n (pc v w hχ) := ⟨_, (liesOver_points_of_mem_placesOver h hw).ind weil (isB_th (ptV L w) hχ)⟩
lemma Ep_pc_eq_lamF_mul_epsH (hc : CFT) (h : k ≤ L) {v w} (hw : w ∈ placesOver₅ h v) {χ : Gal L →* ℂˣ} (hχ : HasFiniteLevel₄ χ) :
    Ep (ptV k v) s (pc v w hχ) = localLambdaFactor (ptV k v) (ptV L w) * heckeLocalEpsilon L (hecke L χ) s w := by
  have a := E.epsilon_induceParameter hD psi' (liesOver_points_of_mem_placesOver h hw) {((irr (ptV L w) hχ, 0), 0)} s
  have b : induceParameter₂ (ptV k v) (ptV L w) (mv (ptV k v) (ptV L w)) {((irr (ptV L w) hχ, 0), 0)} =
    P0 (ptV k v) (pc v w hχ) := Multiset.singleton_bind ..
  have c : parameterDim (l := locOf (ptV L w)) {((irr (ptV L w) hχ, 0), 0)} = 1 := by
    simp [parameterDim, locOf, show (irr (ptV L w) hχ).1 1 = (1 : ℕ) from (isB_th (ptV L w) hχ).one]
  have d : (irr (ptV L w) hχ).1 = chQ (ptV L w) (lc (ptV L w) χ) := by
    exact congrArg subgroupExtendByZero₃ (funext fun g => congrArg Units.val (lc_rec hc (ptV L w) hχ g).symm)
  rw [b, epsilon_parameter_eq_twistedEpsilonFactor hD (exists_isB_pc h hw hχ).choose_spec, c, pow_one] at a
  refine a.trans (congrArg₂ _ rfl ?_)
  rw [parameterEpsilon, Multiset.map_singleton, Multiset.prod_singleton, epsilon_irreducible_eq_twistedEpsilonFactor, Ep, d, ← E.character_mul_normQuasicharacter (rec' hc weil)]
  exact (E.isEps hD).one _ _ _ _ (psi'.std _).2 (psi'.sd _ _ (psi'.std _).2).1
    ((lc_cont hc _ hχ).mul (E.continuous_normQuasicharacter s))
omit hD in
lemma over_self (v : Pl k) : placesOver₅ (le_refl k) v = {v} := by
  ext w
  rw [mem_plOver, mem_singleton, HeightOneSpectrum.ext_iff]
  rfl
lemma lam_self (v : Pl k) : localLambdaFactor (ptV k v) (ptV k v) = 1 := by
  have o := liesOver_points_of_mem_placesOver (le_refl k) (over_self v ▸ mem_singleton_self v)
  have t := isWeilCharacter_iff.1 (E.isCh_one_triv (ptV k v))
  have : restrictConjCharacter (ptV k v).W (mv (ptV k v) (ptV k v))⁻¹ (induceCharacter (ptV k v).W (ptV k v).W (triv (ptV k v).W)) =
      triv (ptV k v).W := funext fun g => by
    rw [o.ind_eq weil (reps_self _) t, Fintype.sum_unique, mul_one]
    exact t.cls weil (inv_mem ⟨mem_Dec.2 o.eq.symm, o.mem⟩) g
  have u := Ep_ne_zero_of_Ch hD (s := 0) ⟨1, t.isWeilCharacter₂⟩
  rw [Ep, nrm_zero, mul_one] at u
  exact (congrArg (fun z => standardEpsilon _ z / _) this).trans (div_self u)
lemma lam_ne (h : k ≤ L) {v w} (hw : w ∈ placesOver₅ h v) : localLambdaFactor (ptV k v) (ptV L w) ≠ 0 := by
  have t := isWeilCharacter_iff.1 (E.isCh_one_triv (ptV L w))
  have u := Ep_ne_zero_of_Ch hD (s := 0) ⟨1, t.isWeilCharacter₂⟩
  have u' := Ep_ne_zero_of_Ch hD (s := 0) ⟨_, ((liesOver_points_of_mem_placesOver h hw).ind weil t).isWeilCharacter₂⟩
  rw [Ep, nrm_zero, mul_one] at u u'
  exact div_ne_zero u' u
omit hD in
lemma Dat.loc (D : Dat k n θ) (v : Pl k) (g) : restrictConjCharacter (ptV k v).W 1 θ g =
    ∑ j, (D.m j : ℂ) * ∑ w ∈ placesOver₅ (D.h j) v, pc v w (D.fl j) g := by
  by_cases hg : g ∈ (ptV k v).W
  · rw [restrictConjCharacter_of_mem hg, inv_one, one_mul, mul_one, D.rel g (weilGroup_le_galoisGroup₂ (ptV k v) hg)]
    exact sum_congr rfl fun j _ => congrArg _ (mackey_ind (D.h j) v (D.fl j) hg)
  · simp [pc, restrictConjCharacter_of_not_mem hg]
theorem eps_fin (hc : CFT) (h : IsArtinCharacter k n θ) (D : Dat k n θ) (v : Pl k) :
    parameterEpsilon (parameterOfCharacter (ptV k v) (restrictConjCharacter (ptV k v).W 1 θ)) s =
      (∏ j, (∏ w ∈ placesOver₅ (D.h j) v, heckeLocalEpsilon (D.L j) (hecke (D.L j) (D.χ j)) s w) ^ D.m j) ∧
    ∀ j, ∏ w ∈ placesOver₅ (D.h j) v, heckeLocalEpsilon (D.L j) (hecke (D.L j) (D.χ j)) s w ≠ 0 := by
  have b := IsArtinCharacter.isB (x := ptV k v) h
  have c : ∀ j, ∀ w ∈ placesOver₅ (D.h j) v, E.Ch (ptV k v) (pc v w (D.fl j)) := fun j w hw =>
    ⟨_, (exists_isB_pc _ hw _).choose_spec.isWeilCharacter₂⟩
  refine ⟨?_, fun j => prod_ne_zero_iff.2 fun w hw => right_ne_zero_of_mul
    (Ep_pc_eq_lamF_mul_epsH hD hc _ hw (D.fl j) ▸ Ep_ne_zero_of_Ch hD (c j w hw))⟩
  rw [parC_eq b, epsilon_parameter_eq_twistedEpsilonFactor hD b, twistedEpsilonFactor_eq_prod_zpow hD D.m ⟨_, b.isWeilCharacter₂⟩ (fun j => E.Ch.sum _ (c j)) fun g =>
    (D.loc v g).trans (by simp only [Finset.sum_apply])]
  have l := D.prodBalance (fun L _ h => ∏ w ∈ placesOver₅ h v, localLambdaFactor (ptV k v) (ptV L w)) fun L _ h =>
    prod_ne_zero_iff.2 fun w hw => lam_ne hD h hw
  simp only [over_self, prod_singleton, lam_self hD, one_pow] at l
  rw [prod_congr rfl fun j _ => by rw [Ep_sum_eq_prod hD _ (c j), prod_congr rfl fun w hw => Ep_pc_eq_lamF_mul_epsH hD hc _ hw (D.fl j),
    prod_mul_distrib, mul_zpow], prod_mul_distrib, l, one_mul]
end ClassFieldsTheory.G
end
end
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory.D IsDedekindDomain NumberField Finset SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ClassFieldsTheory.G
variable {k L : Fld} [NumberField k] [NumberField L] {n : ℕ} {θ : G → ℂ} {s : ℂ}
lemma _root_.HasSum.cfgCongr {A : Type} {f g : A → ℂ} {y} (h : HasSum f y) (e : ∀ x, g x = f x) : HasSum g y :=
  (funext e : g = f) ▸ h
def ut (u : Pl k → ℕ → ℂ) (s : ℂ) (x : Pl k × ℕ) : ℂ :=
  u x.1 (x.2 + 1) * (Ideal.absNorm x.1.asIdeal : ℂ) ^ (-((x.2 + 1 : ℂ) * s)) / (x.2 + 1)
def bl (k : Fld) [NumberField k] (w : Pl L) : Pl k := (ptP k inferInstance (ptV L w).P (ptV L w).max).v
lemma mem_placesOver_iff_placeBelow_eq (h : k ≤ L) {v w} : w ∈ placesOver₅ h v ↔ bl k w = v :=
  ⟨fun hw => HeightOneSpectrum.ext (under_prime_eq_of_mem_placesOver h hw), fun e => mem_over h (congrArg HeightOneSpectrum.asIdeal e)⟩
lemma has_ind (hc' : CFT) (h : k ≤ L) {χ : Gal L →* ℂˣ} (hχ : HasFiniteLevel₄ χ) {y} (hy : HasSum (lt (hc (hecke L χ)) s) y) :
    HasSum (ut (fun v n => ∑ w ∈ placesOver₅ h v, UnramifiedPowerSum (ptV k v) (pc v w hχ) n) s) y := by
  let t : Pl L × ℕ → ℂ := fun x => UnramifiedPowerSum (ptV k (bl k x.1)) (pc (bl k x.1) x.1 hχ) (x.2 + 1)
      * (Ideal.absNorm (bl k x.1).asIdeal : ℂ) ^ (-((x.2 + 1 : ℂ) * s)) / (x.2 + 1)
  have hf := residueDegree_pos₃ h
  let i : Pl L × ℕ → Pl L × ℕ := fun x => (x.1, ff h x.1 * (x.2 + 1) - 1)
  have hi1 : ∀ x, (i x).2 + 1 = ff h x.1 * (x.2 + 1) := fun x => by
    have : 0 < ff h x.1 * (x.2 + 1) := Nat.mul_pos (hf _) (by omega)
    simp only [i]; omega
  have hi : Function.Injective i := by
    rintro ⟨a, b⟩ ⟨c, d⟩ e
    obtain rfl : a = c := congrArg Prod.fst e
    have := (hi1 (a, b)).symm.trans ((congrArg (·.2 + 1) e).trans (hi1 (a, d)))
    have := Nat.eq_of_mul_eq_mul_left (hf a) this
    simpa using this
  have ht : HasSum t y := by
    rw [← hi.hasSum_iff]
    · convert hy using 1
      ext x
      have c1 : (((i x).2 : ℂ) + 1) = ff h x.1 * (x.2 + 1) := by exact_mod_cast hi1 x
      have hf0 : (ff h x.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hf _).ne'
      simp only [Function.comp, t, lt]
      rw [c1, hi1, show (i x).1 = x.1 from rfl, unramifiedPowerSum_mackeyComponent h hc' ((mem_placesOver_iff_placeBelow_eq h).2 rfl), Nat.mul_div_cancel_left _ (hf _),
        absNorm_eq_absNorm_pow_ff h ((mem_placesOver_iff_placeBelow_eq h).2 rfl)]
      split_ifs with u
      · push_cast
        rw [← Complex.natCast_cpow_natCast_mul]
        have : (x.2 : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero x.2
        rw [show (ff h x.1 : ℂ) * -((x.2 + 1) * s) = -(ff h x.1 * (x.2 + 1) * s) by ring]
        field_simp
      · rw [hc, if_neg fun a => u ⟨a, dvd_mul_right _ _⟩]; simp
    · intro x hx
      simp only [t]
      rw [unramifiedPowerSum_mackeyComponent h hc' ((mem_placesOver_iff_placeBelow_eq h).2 rfl), if_neg]
      · simp
      · rintro ⟨-, j, hj⟩
        apply hx
        rcases j with _ | j
        · omega
        · exact ⟨(x.1, j), Prod.ext rfl (by simp only [i]; omega)⟩
  let b : (Σ x : Pl k × ℕ, placesOver₅ h x.1) → Pl L × ℕ := fun p => (p.2.1, p.1.2)
  have hb : Function.Bijective b := ⟨by
    rintro ⟨⟨v, a⟩, w, hw⟩ ⟨⟨v', a'⟩, w', hw'⟩ e
    obtain ⟨rfl, rfl⟩ : w = w' ∧ a = a' := Prod.mk.inj e
    obtain rfl : v = v' := ((mem_placesOver_iff_placeBelow_eq h).1 hw).symm.trans ((mem_placesOver_iff_placeBelow_eq h).1 hw')
    rfl, fun x => ⟨⟨(bl k x.1, x.2), x.1, (mem_placesOver_iff_placeBelow_eq h).2 rfl⟩, rfl⟩⟩
  rw [← (Equiv.ofBijective b hb).hasSum_iff] at ht
  refine ht.sigma fun x => ?_
  convert hasSum_fintype _
  rw [ut, sum_mul, sum_div, ← sum_coe_sort]
  refine sum_congr rfl fun w _ => ?_
  obtain ⟨v, a⟩ := x
  obtain ⟨w, hw⟩ := w
  obtain rfl := (mem_placesOver_iff_placeBelow_eq h).1 hw
  rfl
lemma hc_le (hc' : CFT) {χ : Gal L →* ℂˣ} (hχ : HasFiniteLevel₄ χ) (w) : ‖hc (hecke L χ) w‖ ≤ 1 := by
  by_cases u : UnrAt (hecke L χ) w
  · exact ((congrArg _ (irr_phi hc' (ptV L w) hχ u).symm).trans
      (((irr_unr hc' (ptV L w) hχ).2 u).norm weil _)).le
  · simp [hc, u]
lemma Dat.uu (h : IsArtinCharacter k n θ) (D : Dat k n θ) (v : Pl k) (a) : UnramifiedPowerSum (ptV k v) (restrictConjCharacter (ptV k v).W 1 θ) a =
    ∑ j, (D.m j : ℂ) * ∑ w ∈ placesOver₅ (D.h j) v, UnramifiedPowerSum (ptV k v) (pc v w (D.fl j)) a := by
  have := sum_mul_UU_eq_zero_of_sum_eq_zero (ptV k v) (J := Option (Σ j, placesOver₅ (D.h j) v)) (fun p => p.elim (-1) fun p => D.m p.1)
    (θ := fun p => p.elim (restrictConjCharacter (ptV k v).W 1 θ) fun p => pc v p.2.1 (D.fl p.1))
    (by rintro (_ | p); exacts [⟨_, IsArtinCharacter.isB (x := ptV k v) h⟩, exists_isB_pc _ p.2.2 _]) (fun g => by
      simp only [Fintype.sum_option, Fintype.sum_sigma, Option.elim, D.loc, ← mul_sum,
        sum_coe_sort _ fun w => pc v w (D.fl _) g]
      simp) a
  simp only [Fintype.sum_option, Fintype.sum_sigma, Option.elim, ← mul_sum,
    sum_coe_sort _ fun w => UnramifiedPowerSum (ptV k v) (pc v w (D.fl _)) a] at this
  linear_combination (norm := (push_cast; ring)) -this
lemma has_dat (hc' : CFT) (hS : T.LogEulerTermsSummable) (h : IsArtinCharacter k n θ) (D : Dat k n θ) (hs : 1 < s.re) :
    HasSum (ut (fun v => UnramifiedPowerSum (ptV k v) (restrictConjCharacter (ptV k v).W 1 θ)) s)
      (∑ j, (D.m j : ℂ) * ∑' x, lt (hc (hecke (D.L j) (D.χ j))) s x) := by
  refine (hasSum_sum fun j (_ : j ∈ univ) => (has_ind hc' (D.h j) (D.fl j)
    (hS _ _ s (hc_le hc' (D.fl j)) hs).of_norm.hasSum).mul_left (D.m j : ℂ)).cfgCongr fun x => ?_
  simp only [ut, Dat.uu h D, sum_mul (s := univ), sum_div (s := univ), mul_assoc, mul_div_assoc]
lemma log_exp_hasSum_powerSum_mul_prod_eq_one (M : Multiset ℂ) (h : ∀ β ∈ M, ‖β‖ ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) : ∃ a,
    HasSum (fun n : ℕ => (M.map (· ^ (n + 1))).sum * z ^ (n + 1) / (n + 1)) a ∧
      Complex.exp a * (M.map fun β => 1 - β * z).prod = 1 := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons β M ih =>
    obtain ⟨a, a1, a2⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have l : ‖β * z‖ < 1 := by
      rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (h β (by simp)) (norm_nonneg _) hz
    have b := (hasSum_nat_add_iff' 1).2 (Complex.hasSum_taylorSeries_neg_log l)
    have n0 : 1 - β * z ≠ 0 := fun e => by rw [← sub_eq_zero.1 e] at l; simp at l
    refine ⟨_, by simpa [add_mul, add_div, mul_pow] using b.add a1, ?_⟩
    rw [Complex.exp_add, Complex.exp_neg, Complex.exp_log n0, Multiset.map_cons, Multiset.prod_cons,
      mul_mul_mul_comm, a2, inv_mul_cancel₀ n0, mul_one]
lemma loc_log {x : Pt} (h : IsSmoothCharacterBounded True x.k x.P n θ) (hs : 1 < s.re) : ∃ a,
    HasSum (fun n : ℕ => UnramifiedPowerSum x θ (n + 1) * (x.q : ℂ) ^ (-((n + 1 : ℂ) * s)) / (n + 1)) a ∧
      Complex.exp a * ParameterLFactorInv (parameterOfCharacter x θ) s = 1 := by
  have q1 := (weil.phi x).2.2.1
  obtain ⟨a, a1, a2⟩ := log_exp_hasSum_powerSum_mul_prod_eq_one (((boundedConstituents x.k x.P θ).filter IsUnramifiedIrreducible).map fun c => c.1 (Phi x.k x.P)) (fun β hβ => by
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hβ
    exact ((Multiset.of_mem_filter hc).norm weil x).le) (z := (x.q : ℂ) ^ (-s)) (by
      rw [Complex.norm_natCast_cpow_of_pos (by omega)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast q1) (by simp; linarith))
  refine ⟨a, ?_, Eq.trans (congrArg _ ?_) a2⟩
  · refine a1.cfgCongr fun n => ?_
    rw [← Complex.cpow_nat_mul, UnramifiedPowerSum]; congr 3; push_cast; ring
  · rw [parC_eq h, P0]
    generalize boundedConstituents x.k x.P θ = M
    induction M using Multiset.induction_on with
    | empty => rfl
    | cons c M ih =>
      simp only [ParameterLFactorInv, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
      rw [ih]
      by_cases u : IsUnramifiedIrreducible c <;> simp [u, locOf]
lemma trace_pow_satake_eq_unramifiedPowerSum {x : Pt} (h : IsSmoothCharacterBounded True x.k x.P n θ) (u : ∀ c ∈ boundedConstituents x.k x.P θ, IsUnramifiedIrreducible c) :
    Unr (parameterOfCharacter x θ) ∧ ∀ a, DirichletSeriesPositivity.trPow (sat (parameterOfCharacter x θ)) a = UnramifiedPowerSum x θ a := by
  rw [parC_eq h]
  refine ⟨fun a ha => ?_, fun a => ?_⟩
  · obtain ⟨_, ha', rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨c, hb, rfl⟩ := Multiset.mem_map.1 ha'
    exact ⟨rfl, u c hb⟩
  · rw [UnramifiedPowerSum, Multiset.filter_eq_self.2 u]
    simp [DirichletSeriesPositivity.trPow, sat, P0, locOf]
lemma split_sum {A : Type} {u : A × ℕ → ℂ} {y} (hy : HasSum u y) (S : Finset A) {a : A → ℂ}
    (ha : ∀ v ∈ S, HasSum (fun n => u (v, n)) (a v)) {p : A → Prop} (hp : ∀ v, p v ↔ v ∉ S) :
    HasSum (fun x : {v // p v} × ℕ => u (x.1.1, x.2)) (y - ∑ v ∈ S, a v) := by
  have b := hasSum_sum (f := fun v x => if x.1 = v then u x else 0) fun v hv =>
    ((Prod.mk_right_injective v).hasSum_iff (by
      rintro ⟨w, n⟩ hx; exact if_neg fun e => hx ⟨n, by rw [← e]⟩)).1 (by simpa [Function.comp_def] using ha v hv)
  have hi : Function.Injective fun x : {v // p v} × ℕ => (x.1.1, x.2) :=
    Subtype.val_injective.prodMap Function.injective_id
  have c := (hi.hasSum_iff (by
    rintro ⟨w, n⟩ hx
    have : w ∈ S := by_contra fun e => hx ⟨(⟨w, (hp w).2 e⟩, n), rfl⟩
    simp [this])).2 (hy.sub b)
  refine c.cfgCongr fun x => ?_
  simp [(hp _).1 x.1.2]
end ClassFieldsTheory.G
end
end
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory.D IsDedekindDomain NumberField Finset SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ClassFieldsTheory.G
open SymmetricPowerDeduction InfinitePlace
variable {K : TotallyRealSubfield} {L : Fld} [NumberField L] {n : ℕ} {θ : G → ℂ}
abbrev cj (v : TotallyRealFieldInfinitePlace K) : G := Classical.epsilon (IsConjAt K.K v)
lemma isConjAt_chosenConjugation (v : TotallyRealFieldInfinitePlace K) : IsConjAt K.K v (cj v) := Classical.epsilon_spec (p := IsConjAt K.K v) (by
  obtain ⟨ψ, h⟩ := exists_ext K.K v.embedding
  obtain ⟨c, hc⟩ := emb_rel ψ (ComplexEmbedding.conjugate ψ)
  exact ⟨c, ψ, (congrArg InfinitePlace.mk (RingHom.ext h)).trans v.mk_embedding, hc⟩)
lemma chosenConjugation_mem_galois (v : TotallyRealFieldInfinitePlace K) : cj v ∈ CharactersWithLocalConditions.Gal K.K := by simpa using E.conj_mem v K 1
lemma chosenConjugation_mul_self (v : TotallyRealFieldInfinitePlace K) : cj v * cj v = 1 := by
  obtain ⟨φ, -, h⟩ := isConjAt_chosenConjugation v
  ext z
  exact φ.injective (by simp [h])
lemma sum_real (hc : CFT) (h : K.K ≤ L) {χ : CharactersWithLocalConditions.Gal L →* ℂˣ} (hχ : HasFiniteLevel₄ χ) :
    ∑ v : TotallyRealFieldInfinitePlace K, induceCharacter (CharactersWithLocalConditions.Gal K.K) (CharactersWithLocalConditions.Gal L) (th χ) (cj v) = ∑ w : RealInfinitePlace₂ L, (hecke L χ (atR w (-1)) : ℂ) := by
  obtain ⟨T, _, r, H⟩ := exists_reps _ _ (fi K.K L)
  choose φ φ1 φ2 using fun v : TotallyRealFieldInfinitePlace K => isConjAt_chosenConjugation v
  let F : (L →+* ℂ) → ℂ := fun ψ =>
    if h : ComplexEmbedding.IsReal ψ then (hecke L χ (atR (mkReal ⟨ψ, h⟩) (-1)) : ℂ) else 0
  let e : TotallyRealFieldInfinitePlace K × T → (L →+* ℂ) := fun p => (twistedEmbedding₃ (φ p.1) (r p.2)).comp (algebraMap L Qb)
  have e1 : ∀ v, ∀ g ∈ CharactersWithLocalConditions.Gal K.K, (twistedEmbedding₃ (φ v) g).comp (algebraMap K.K Qb) = (φ v).comp (algebraMap K.K Qb) :=
    fun v g hg => RingHom.ext fun z => congrArg (φ v) (mem_Gal.1 hg z z.2)
  have hb : Function.Bijective e := ⟨by
    rintro ⟨v, t⟩ ⟨v', t'⟩ a
    obtain rfl : v = v' := by
      rw [← φ1 v, ← φ1 v', ← e1 v _ (H.mem t), ← e1 v' _ (H.mem t')]
      exact congrArg _ (RingHom.ext fun z => congr($a ⟨z, h z.2⟩))
    refine congrArg _ (H.inj _ _ (mem_Gal.2 fun z hz => ?_))
    have : r t z = r t' z := (φ v).injective congr($a ⟨z, hz⟩)
    rw [AlgEquiv.mul_apply, ← this]; exact (r t).symm_apply_apply z, fun ψ => by
    obtain ⟨Ψ, a⟩ := exists_ext L ψ
    let v : TotallyRealFieldInfinitePlace K := .mk (Ψ.comp (algebraMap K.K Qb))
    obtain ⟨g, hg⟩ := emb_rel (φ v) Ψ
    have := φ1 v
    rw [mk_eq_iff, emb_real, or_self] at this
    obtain ⟨t, ht⟩ := H.ex g (mem_Gal.2 fun z hz => (φ v).injective ((hg z).trans congr($this ⟨z, hz⟩).symm))
    refine ⟨(v, t), RingHom.ext fun z => Eq.trans ?_ ((hg z).trans (a z))⟩
    have := congrArg (r t) (mem_Gal.1 ht z z.2)
    rw [← AlgEquiv.mul_apply, mul_inv_cancel_left] at this
    exact congrArg (φ v) this.symm⟩
  have k : ∀ p : TotallyRealFieldInfinitePlace K × T, th χ ((r p.2)⁻¹ * cj p.1 * r p.2) = F (e p) := fun ⟨v, t⟩ => by
    have b : ∀ z, twistedEmbedding₃ (φ v) (r t) (((r t)⁻¹ * cj v * r t) z) = starRingEnd ℂ (twistedEmbedding₃ (φ v) (r t) z) := fun z => by
      refine Eq.trans ?_ (φ2 v _)
      show φ v (r t _) = φ v (cj v (r t z))
      rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply]; congr 2; group
    by_cases a : (r t)⁻¹ * cj v * r t ∈ CharactersWithLocalConditions.Gal L
    · have u : ComplexEmbedding.IsReal (e (v, t)) := ComplexEmbedding.isReal_iff.2 (RingHom.ext fun z =>
        (b z).symm.trans (congrArg _ (mem_Gal.1 a z z.2)))
      rw [th_mem χ a]
      refine Eq.trans ?_ (dif_pos u).symm
      exact congrArg _ (((hecke_inf hc.gr L hχ.cont).1 (mkReal ⟨_, u⟩) (-1)).2 (by simp) ⟨_, a⟩ ⟨_, rfl, b⟩).symm
    · rw [th_not χ a]
      symm; exact (dif_neg fun u => a (mem_Gal.2 fun z hz => (twistedEmbedding₃ (φ v) (r t)).injective
        ((b z).trans (RingHom.congr_fun (ComplexEmbedding.isReal_iff (φ := e (v, t))|>.1 u) (⟨z, hz⟩ : L)))))
  simp only [fun v => ind_th χ H (chosenConjugation_mem_galois v)]
  rw [← Fintype.sum_prod_type', Fintype.sum_bijective e hb _ F k, ← mkReal.sum_comp,
    ← Fintype.sum_subtype_add_sum_subtype ComplexEmbedding.IsReal]
  exact (congrArg₂ _ (sum_congr rfl fun ψ _ => dif_pos ψ.2) (sum_eq_zero fun ψ _ => dif_neg ψ.2)).trans (add_zero _)
lemma sum_odd (ω : IdeleGroup₄ L →* ℂˣ) :
    ∑ w : RealInfinitePlace₂ L, (ω (atR w (-1)) : ℂ) = nrRealPlaces L - 2 * (odd ω).card := by
  have : ∀ w, (ω (atR w (-1)) : ℂ) = 1 - 2 * if ω (atR w (-1)) ≠ 1 then 1 else 0 := fun w => by
    have : (ω (atR w (-1)) : ℂ) * ω (atR w (-1)) = 1 := by
      rw [← Units.val_mul, ← map_mul, ← map_mul]; simp
    rcases mul_self_eq_one_iff.1 this with e | e
    · rw [if_neg (not_not.2 (Units.ext e)), e]; simp
    · rw [if_pos fun a => by rw [a] at e; norm_num at e, e]; norm_num
  rw [sum_congr rfl fun w _ => this w, sum_sub_distrib, ← mul_sum, odd, sum_boole]; simp [nrRealPlaces]; congr!
lemma tr_idem {A : Mat n ℂ} (h : A * A = A) : ∃ a : ℕ, A.trace = a := by
  have : IsIdempotentElem (Matrix.toLin' A) := by rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  exact ⟨_, (Matrix.trace_toLin'_eq A).symm.trans (LinearMap.isProj_range_iff_isIdempotentElem _ |>.2 this).trace⟩
lemma IsArtinCharacter.ab (h : IsArtinCharacter K.K n θ) (v : TotallyRealFieldInfinitePlace K) : ∃ a b : ℕ, a + b = n ∧ θ (cj v) = a - b ∧
    artinLocalParameters K θ (.inr v) = Multiset.replicate a (.inl (false, 0), 0) + Multiset.replicate b (.inl (true, 0), 0) := by
  obtain ⟨ρ, N, -, -, rfl⟩ := h
  have e1 : ch ρ 1 = n := by simp [ch, subgroupExtendByZero_of_mem₂ _ (one_mem _), show (⟨1, one_mem _⟩ : CharactersWithLocalConditions.Gal K.K) = 1 from rfl]
  have e2 : ch ρ (cj v) = (ρ ⟨_, chosenConjugation_mem_galois v⟩).trace := subgroupExtendByZero_of_mem₂ _ _
  have e3 : ρ ⟨_, chosenConjugation_mem_galois v⟩ * ρ ⟨_, chosenConjugation_mem_galois v⟩ = 1 := by
    rw [← map_mul, ← map_one ρ]; exact congrArg ρ (Subtype.ext (chosenConjugation_mul_self v))
  generalize ρ ⟨_, chosenConjugation_mem_galois v⟩ = A at e2 e3
  obtain ⟨a, ha⟩ := tr_idem (A := (1 / 2 : ℂ) • (1 + A)) (by
    simp only [smul_mul_smul, mul_add, add_mul, e3, mul_one, one_mul]; module)
  obtain ⟨b, hb⟩ := tr_idem (A := (1 / 2 : ℂ) • (1 - A)) (by
    simp only [smul_mul_smul, mul_sub, sub_mul, e3, mul_one, one_mul]; module)
  simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul] at ha hb
  have a1 : (ch ρ 1 + ch ρ (cj v)) / 2 = a := by rw [e1, e2, ← ha]; ring
  have b1 : (ch ρ 1 - ch ρ (cj v)) / 2 = b := by rw [e1, e2, ← hb]; ring
  refine ⟨a, b, Nat.cast_injective (R := ℂ) (by push_cast; rw [← ha, ← hb]; ring), by rw [e2, ← ha, ← hb]; ring, ?_⟩
  simp only [artinLocalParameters, a1, b1, Complex.natCast_re, Nat.floor_natCast]
lemma prod_zpow_eq_zpow_sum₁₅ {J : Type} (S : Finset J) (a : J → ℤ) {z : ℂ} (hz : z ≠ 0) : ∏ j ∈ S, z ^ a j = z ^ ∑ j ∈ S, a j := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih => rw [prod_insert hj, sum_insert hj, ih, zpow_add₀ hz]
lemma Gam_eq (p : Finset (RealInfinitePlace₂ L)) (s : ℂ) : Gam p s = Complex.Gammaℂ s ^ (nrComplexPlaces L : ℤ) *
    Complex.Gammaℝ s ^ (nrRealPlaces L - p.card : ℤ) * Complex.Gammaℝ (s + 1) ^ (p.card : ℤ) := by
  rw [Gam, ← prod_mul_prod_compl p, prod_congr rfl fun w hw => by rw [if_pos hw],
    prod_congr (s₁ := pᶜ) rfl fun w hw => by rw [if_neg (mem_compl.1 hw), add_zero], prod_const, prod_const,
    show nrRealPlaces L = #p + #pᶜ by rw [card_add_card_compl, nrRealPlaces]; congr!]
  simp only [zpow_natCast, Nat.cast_add, add_sub_cancel_left]; ring
theorem real_all (hc : CFT) (h : IsArtinCharacter K.K n θ) (D : Dat K.K n θ) :
    (∀ s, ∏ v : TotallyRealFieldInfinitePlace K, parameterEpsilon (artinLocalParameters K θ (.inr v)) s =
      ∏ j, (Complex.I ^ (odd (hecke (D.L j) (D.χ j))).card) ^ D.m j) ∧ ∀ s : ℂ, 0 < s.re →
    (∏ j, Gam (odd (hecke (D.L j) (D.χ j))) s ^ D.m j) * ∏ v : TotallyRealFieldInfinitePlace K, ParameterLFactorInv (artinLocalParameters K θ (.inr v)) s = 1 := by
  choose a b h1 h2 h3 using h.ab
  have := K.tr
  have r1 := D.weighted_sum_balance fun L _ => nrRealPlaces L
  have r2 := D.weighted_sum_balance fun L _ => nrComplexPlaces L
  have r3 : ∑ v, (a v : ℤ) + ∑ v, (b v : ℤ) = n * nrRealPlaces K.K := by
    simp only [← sum_add_distrib, ← Nat.cast_add, h1, sum_const, card_univ, card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero]; simp [mul_comm]
  have r4 : ∑ v, (a v : ℤ) - ∑ v, (b v : ℤ) =
      ∑ j, D.m j * (nrRealPlaces (D.L j) - 2 * (odd (hecke (D.L j) (D.χ j))).card) := Int.cast_injective (α := ℂ) (by
    push_cast
    simp only [← sum_sub_distrib, ← h2, ← sum_odd, ← sum_real hc (D.h _) (D.fl _), mul_sum]
    rw [sum_comm]; exact sum_congr rfl fun v _ => D.rel _ (chosenConjugation_mem_galois v))
  simp only [mul_sub, sum_sub_distrib, mul_left_comm _ (2 : ℤ), ← mul_sum] at r4
  have b1 : ∑ j, ((odd (hecke (D.L j) (D.χ j))).card : ℤ) * D.m j = ∑ v, (b v : ℤ) := by
    simp only [mul_comm _ (D.m _)]; beta_reduce at r1; linarith
  have a1 : ∑ j, (nrRealPlaces (D.L j) - (odd (hecke (D.L j) (D.χ j))).card : ℤ) * D.m j = ∑ v, (a v : ℤ) := by
    simp only [sub_mul, sum_sub_distrib, b1]; simp only [mul_comm _ (D.m _)] at b1 ⊢; beta_reduce at r1; linarith
  have c1 : ∑ j, (nrComplexPlaces (D.L j) : ℤ) * D.m j = 0 := by
    simpa [mul_comm _ (D.m _)] using r2
  refine ⟨fun s => ?_, fun s hs => ?_⟩
  · simp only [← zpow_natCast, ← zpow_mul, prod_zpow_eq_zpow_sum₁₅ _ _ Complex.I_ne_zero, b1]
    rw [← prod_zpow_eq_zpow_sum₁₅ _ _ Complex.I_ne_zero]
    refine prod_congr rfl fun v _ => ?_
    rw [h3]; simp [parameterEpsilon, WeilDeligneTheory.loc, locR, realEpsilon]
  · have g1 := Complex.Gammaℝ_ne_zero_of_re_pos hs
    have g2 := Complex.Gammaℝ_ne_zero_of_re_pos (s := s + 1) (by simp; linarith)
    have g3 : Complex.Gammaℂ s ≠ 0 := Complex.Gammaℝ_mul_Gammaℝ_add_one s ▸ mul_ne_zero g1 g2
    simp only [Gam_eq _ s, mul_zpow, ← zpow_mul, prod_mul_distrib, prod_zpow_eq_zpow_sum₁₅ _ _ g1, prod_zpow_eq_zpow_sum₁₅ _ _ g2, prod_zpow_eq_zpow_sum₁₅ _ _ g3,
      a1, b1, c1, zpow_zero, one_mul]
    rw [← prod_zpow_eq_zpow_sum₁₅ _ _ g1, ← prod_zpow_eq_zpow_sum₁₅ _ _ g2, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_eq_one fun v _ => ?_
    rw [h3]; simp [ParameterLFactorInv, WeilDeligneTheory.loc, locR, RI.RealWeilLFactorInv]
    field_simp
end ClassFieldsTheory.G
end
end
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory.D IsDedekindDomain NumberField Finset SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ClassFieldsTheory.G
open SymmetricPowerDeduction SymmetricPowerDeduction.AutomorphicData InfinitePlace Filter
variable {K : TotallyRealSubfield} {n : ℕ} {θ : G → ℂ}
lemma prod_pow_toNat_eq_prod_mul_prod_zpow {J : Type} [Fintype J] (m : J → ℤ) {a : J → ℂ} (h : ∀ j, a j ≠ 0) :
    ∏ j, a j ^ (m j).toNat = (∏ j, a j ^ (-m j).toNat) * ∏ j, a j ^ m j := by
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (h j)]; congr 1; omega
lemma Gam_ne {L : Fld} [NumberField L] (p : Finset (RealInfinitePlace₂ L)) {s : ℂ} (hs : 0 < s.re) : Gam p s ≠ 0 := by
  have g1 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have g2 := Complex.Gammaℝ_ne_zero_of_re_pos (s := s + 1) (by simp; linarith)
  have g3 : Complex.Gammaℂ s ≠ 0 := Complex.Gammaℝ_mul_Gammaℝ_add_one s ▸ mul_ne_zero g1 g2
  rw [Gam_eq p s]
  exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ g3) (zpow_ne_zero _ g1)) (zpow_ne_zero _ g2)
lemma ev_big (S₀ : Finset (TotallyRealFieldFinitePlace K)) : ∀ᶠ S : Finset (SymmetricPowerDeduction.Pl K) in atTop, S₀ ⊆ S.toLeft ∧ S.toRight = univ :=
  (eventually_ge_atTop (S₀.disjSum univ)).mono fun _ h =>
    ⟨fun _ hv => mem_toLeft.2 (h (inl_mem_disjSum.2 hv)),
      eq_univ_of_forall fun v => mem_toRight.2 (h (inr_mem_disjSum.2 (mem_univ v)))⟩
lemma prod_places_eq_toLeft_mul_right {S : Finset (SymmetricPowerDeduction.Pl K)} (h : S.toRight = univ) (F : SymmetricPowerDeduction.Pl K → ℂ) :
    ∏ v ∈ S, F v = (∏ v ∈ S.toLeft, F (.inl v)) * ∏ v, F (.inr v) := by
  conv_lhs => rw [← toLeft_disjSum_toRight (u := S), prod_disjSum, h]
def Dat.P (D : Dat K.K n θ) (f : D.J → ℂ → ℂ) (s : ℂ) : ℂ :=
  (∏ j, f j s ^ (-D.m j).toNat) * (s * (1 - s)) ^ ∑ j, (D.m j).toNat
def Dat.F (D : Dat K.K n θ) (f : D.J → ℂ → ℂ) (s : ℂ) : ℂ :=
  (∏ j, f j s ^ (D.m j).toNat) * (s * (1 - s)) ^ ∑ j, (-D.m j).toNat
def Dat.Ok (D : Dat K.K n θ) (f : D.J → ℂ → ℂ) : Prop := ∀ j s, 1 < s.re → f j s =
  s * (1 - s) * Gam (odd (hecke (D.L j) (D.χ j))) s * EulerProductLFunction (hc (hecke (D.L j) (D.χ j))) s
lemma Dat.P_ne (D : Dat K.K n θ) {f} (hf : D.Ok f) : D.P f ≠ 0 := fun e =>
  mul_ne_zero (prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (by
    rw [hf j 2 (by simp)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Gam_ne _ (by simp))) (Complex.exp_ne_zero _)))
    (pow_ne_zero _ (by norm_num)) (congrFun e 2)
theorem isLam (hc' : CFT) (hS : T.LogEulerTermsSummable) (R : Rest) (h : IsArtinCharacter K.K n θ) (D : Dat K.K n θ) {f} (hf : D.Ok f) :
    IsLam (W := world R) (artinLocalParameters K θ) (D.P f) (D.F f) := by
  obtain ⟨S₀, h0⟩ := h.unr
  refine (ev_big S₀).mono fun S hS' => ⟨1, fun s hs => ?_⟩
  have b := fun v : TotallyRealFieldFinitePlace K => IsArtinCharacter.isB (x := pt K v) h
  choose a a1 a2 using fun v => loc_log (b v) hs
  have y := split_sum (has_dat hc' hS h D hs) S.toLeft (a := a) (fun v _ => (a1 v).cfgCongr fun i => by
    rw [ut, (weil.phi (pt K v)).2.2.2]; rfl) (p := fun v => Sum.inl v ∉ S) fun v => mem_toLeft.not.symm
  refine ⟨_, ⟨_, y.cfgCongr fun x => ?_, rfl⟩, ?_⟩
  · exact congrArg (fun z => z * _ / _)
      ((trace_pow_satake_eq_unramifiedPowerSum (b x.1.1) (h0 _ fun e => x.1.2 (mem_toLeft.1 (hS'.1 e)))).2 _)
  have s0 : 0 < s.re := by linarith
  have r := (real_all hc' h D).2 s s0
  have k : Complex.exp (∑ v ∈ S.toLeft, a v) * ∏ v ∈ S.toLeft, ParameterLFactorInv (artinLocalParameters K θ (.inl v)) s = 1 := by
    rw [Complex.exp_sum, ← prod_mul_distrib]; exact prod_eq_one fun v _ => a2 v
  have z := prod_pow_toNat_eq_prod_mul_prod_zpow D.m (a := fun j => Gam (odd (hecke (D.L j) (D.χ j))) s * EulerProductLFunction (hc (hecke (D.L j) (D.χ j))) s)
    fun j => mul_ne_zero (Gam_ne _ s0) (Complex.exp_ne_zero _)
  have l : ∏ j, EulerProductLFunction (hc (hecke (D.L j) (D.χ j))) s ^ D.m j =
      Complex.exp (∑ j, (D.m j : ℂ) * ∑' x, lt (hc (hecke (D.L j) (D.χ j))) s x) := by
    simp only [Complex.exp_sum, Complex.exp_int_mul, EulerProductLFunction]
  simp only [mul_zpow, prod_mul_distrib, l] at z
  refine (congrArg _ (prod_places_eq_toLeft_mul_right hS'.2 fun v => ParameterLFactorInv (artinLocalParameters K θ v) s)).trans ?_
  simp only [Dat.F, Dat.P, hf _ s hs, mul_assoc (s * (1 - s)), mul_pow (s * (1 - s)), prod_mul_distrib,
    prod_pow_eq_pow_sum, z]
  rw [Complex.exp_sub, eq_inv_of_mul_eq_one_right k, eq_inv_of_mul_eq_one_right r]
  have := left_ne_zero_of_mul_eq_one r
  field_simp
lemma dual_fam (R : Rest) (h : IsArtinCharacter K.K n θ) : dualFamily₂ (W := world R) (artinLocalParameters K θ) = artinLocalParameters K fun g => θ g⁻¹ := by
  funext v
  rcases v with v | v
  · refine Z_inj weil (pt K v) (funext fun t => funext fun g => (Z_dual weil _ _ t g).trans ?_)
    refine (invariant_parameterOfCharacter weil _ (IsArtinCharacter.isB (x := pt K v) h) t _).trans
      (Eq.trans ?_ (invariant_parameterOfCharacter weil _ (IsArtinCharacter.isB (x := pt K v) h.dual) t _).symm)
    by_cases hg : g ∈ (pt K v).W
    · simp [restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem (inv_mem hg)]
    · rw [restrictConjCharacter_of_not_mem hg, restrictConjCharacter_of_not_mem (mt inv_mem_iff.1 hg)]
  · simp only [artinLocalParameters, dualFamily₂, inv_one, inv_eq_of_mul_eq_one_right (chosenConjugation_mul_self v)]
    show Multiset.map _ _ = _
    simp [world, WeilDeligneTheory.loc, locR, RI.dual]
lemma tend {L : Fld} [NumberField L] (h : K.K ≤ L) :
    Tendsto (fun S : Finset (SymmetricPowerDeduction.Pl K) => S.toLeft.biUnion (placesOver₅ h)) atTop atTop :=
  tendsto_atTop_finset_of_monotone (fun _ _ e => biUnion_subset_biUnion_of_subset_left _ (toLeft_subset_toLeft e))
    fun w => ⟨{.inl (bl K.K w)}, mem_biUnion.2 ⟨_, mem_toLeft.2 (mem_singleton_self _), (mem_placesOver_iff_placeBelow_eq h).2 rfl⟩⟩
lemma eps_all (hc' : CFT) (hD : DeligneEpsilonExistsUnique₂) (h : IsArtinCharacter K.K n θ) (D : Dat K.K n θ) {S : Finset (SymmetricPowerDeduction.Pl K)}
    (hS : S.toRight = univ) (s : ℂ) (e : D.J → ℂ) (he : ∀ j, e j = Complex.I ^ (odd (hecke (D.L j) (D.χ j))).card *
      ∏ w ∈ S.toLeft.biUnion (placesOver₅ (D.h j)), heckeLocalEpsilon (D.L j) (hecke (D.L j) (D.χ j)) s w) :
    (∀ j, e j ≠ 0) ∧ ∏ v ∈ S, parameterEpsilon (artinLocalParameters K θ v) s = ∏ j, e j ^ D.m j := by
  have a : ∀ j, e j = _ := fun j => (he j).trans (congrArg _ (prod_biUnion fun v _ v' _ d =>
    disjoint_left.2 fun w a b => d (((mem_placesOver_iff_placeBelow_eq _).1 a).symm.trans ((mem_placesOver_iff_placeBelow_eq _).1 b))))
  refine ⟨fun j => a j ▸ mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
    (prod_ne_zero_iff.2 fun v _ => (eps_fin hD hc' h D v).2 j), ?_⟩
  rw [prod_places_eq_toLeft_mul_right hS, (real_all hc' h D).1 s, prod_congr (f := fun v => parameterEpsilon (artinLocalParameters K θ (.inl v)) s) rfl
    fun v _ => (eps_fin hD hc' h D v).1, Finset.prod_comm,
    ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by rw [a, mul_zpow, mul_comm, prod_zpow]
lemma eps_ae (hc' : CFT) (hD : DeligneEpsilonExistsUnique₂) (h : IsArtinCharacter K.K n θ) :
    ∃ S : Finset (TotallyRealFieldFinitePlace K), ∀ v ∉ S, ∀ s, parameterEpsilon (artinLocalParameters K θ (.inl v)) s = 1 := by
  obtain ⟨S, h0⟩ := h.unr
  have := eventually_cofinite.1 (psi'.ae K.K)
  refine ⟨S ∪ this.toFinset, fun v hv s => (E.eps' hD (rec' hc' weil) psi' trGood).unr (pt K v) _ _ s (psi'.std _).2
    (by_contra fun e => hv (mem_union_right _ (this.mem_toFinset.2 e)))
    (trace_pow_satake_eq_unramifiedPowerSum (IsArtinCharacter.isB (x := pt K v) h) (h0 v fun e => hv (mem_union_left _ e))).1⟩
end ClassFieldsTheory.G
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions WeilDeligneTheory ClassFieldsTheory.D ClassFieldsTheory.G NumberField Finset SymmetricPowerDeduction.Loc Filter
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ClassFieldsTheory
theorem del511 (hc' : CFT) (hD : DeligneEpsilonExistsUnique₂) (hF : T.HeckeFunctionalEquation₃) (hS : T.LogEulerTermsSummable) (hB : T.Brauer0) : Del511 := by
  intro R K n ρ N fd hρ
  have h : IsArtinCharacter K.K n (ch ρ) := ⟨ρ, N, fd, hρ, rfl⟩
  generalize ch ρ = θ at h
  obtain ⟨D⟩ := ex_dat hB h
  choose f g df dg h1 h2 _ using fun j => hF (D.L j) _ ((D.fl j).hk hc')
  have of : D.Ok f := fun j s hs => (h1 j s hs).1
  have og : D.dual.Ok g := fun j s hs => ((h1 j s hs).2).trans (by
    show _ = _ * Gam (odd (hecke (D.L j) (D.χ j)⁻¹)) s * EulerProductLFunction (hc (hecke (D.L j) (D.χ j)⁻¹)) s
    rw [hecke_inv (D.fl j)]; simp [odd])
  obtain ⟨S₀, h0⟩ := eps_ae hc' hD h
  obtain ⟨S, ⟨a1, a2⟩, a3⟩ := ((ev_big S₀).and (eventually_all.2 fun j => (tend (D.h j)).eventually (h2 j))).exists
  have d : ∀ {u : D.J → ℂ → ℂ} (a : D.J → ℕ) (b : ℕ), (∀ j, Differentiable ℂ (u j)) →
    Differentiable ℂ fun s => (∏ j, u j s ^ a j) * (s * (1 - s)) ^ b := fun a b hu => by fun_prop
  refine ⟨D.F f, D.dual.F g, fun s => ∏ v ∈ S, parameterEpsilon (artinLocalParameters K θ v) s, D.P f, D.dual.P g, d _ _ df, d _ _ dg,
    d _ _ df, d _ _ dg, D.P_ne of, D.dual.P_ne og, isLam hc' hS R h D of,
    dual_fam R h ▸ isLam hc' hS R h.dual D.dual og, (eventually_ge_atTop S).mono fun S' e s => ?_, fun s => ?_⟩
  · refine prod_subset e ?_
    rintro (v | v) - hv
    · exact h0 v (fun a => hv (mem_toLeft.1 (a1 a))) s
    · exact (hv (mem_toRight.1 (a2 ▸ mem_univ v))).elim
  · obtain ⟨b1, b2⟩ := eps_all hc' hD h D a2 s _ fun _ => rfl
    have z := prod_pow_toNat_eq_prod_mul_prod_zpow D.m b1
    show (_ * _) * ((∏ j, g j (1 - s) ^ (-D.m j).toNat) * _ ^ ∑ j, (D.m j).toNat) =
      _ * (_ * _) * ((∏ j, g j (1 - s) ^ (D.m j).toNat) * _ ^ ∑ j, (-D.m j).toNat)
    have k : ∀ a : D.J → ℕ, ∏ j, f j s ^ a j = _ * ∏ j, g j (1 - s) ^ a j := fun a =>
      (prod_congr rfl fun j _ => by rw [a3 j s, mul_pow]).trans prod_mul_distrib
    beta_reduce
    rw [b2, k, k, z, sub_sub_cancel, mul_comm (1 - s) s]
    ring
end ClassFieldsTheory
end
end
