import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.Isotropy.CramerRule
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisNumbers
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.Vector
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.SelmerVanishing.LocalConditions
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.GreenKernel
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.SelmerVanishing
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.Frame
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.Tr.Iso
open Matrix Function Lines ArtinSoluble.R.Setting ArtinSoluble.R.Setting.PointWeights
open Rep (Chain Indep GModel)
open ArtinSoluble.R.Red (marksK baseFieldRows IsTw SimpleFor)
attribute [local instance] R.Moduli.isCompleteNoetherianLocal_iwasawa
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : R.SliceRing p D.d} [X.Principal] {B : D.Layer} {Q Q' : Finset D.Probe} {S T : Set (Place p)}
  {A : Type} [CommRing A] [IsLocalRing A] [Algebra (Iwasawa X.Λbar D.Γ) A] {η : B.Gal →* A}
set_option quotPrecheck false
local notation "Ω" => Iwasawa (R.SliceRing.Λbar X) (R.Setting.Γ D)
local notation "𝕜" => IsLocalRing.ResidueField A

variable (X A) in
def θ : D.W →* A := (algebraMap Ω A).toMonoidHom.comp ((Units.coeHom _).comp (D.θtw X D.Γ))

theorem base_K1 {g : D.GK} (h : g.1 ∈ D.K1) : (D.VΓ X).base A g = diagonal fun j => algebraMap Ω A (Iwasawa.of _ (D.toΓ g)) * θ X A (D.ξ j g) := by
  rw [MatRep.map_apply, show D.VΓ X g = Iwasawa.of X.Λbar (D.toΓ g) • D.V (D.θtw X D.Γ) g from rfl, V_K1 _ _ h, ← diagonal_smul, diagonal_map (RingHom.map_zero _)]
  exact congrArg diagonal (funext fun _ => RingHom.map_mul _ _ _)

variable (X η) in
theorem isTw (a : Adm B S) : IsTw Ω (rep X η) S (θ X A) := by
  have e : ∀ g, D.VΓ X g = Iwasawa.of X.Λbar (D.toΓ g) • D.V (D.θtw X D.Γ) g := fun _ => rfl
  have hq (q : D.Probe) : q.w ∉ pPlaces p := q.notMem_pPlaces
  refine IsTw.twist ⟨(VΓ_isRep subset_rfl).base A, isLevel_pPlaces _, hq, fun g i j => ?_, fun g hg => ?_, fun q => ?_⟩ a.anti _ a.level.pPlaces_subset a.level a.good
    fun g ⟨w, n, m⟩ => by rw [B.toGal_eq_one.2 (a.unram w n ⟨m, g.2⟩), MonoidHom.map_one]
  · simp only [MatRep.map_apply, map_apply, e, Matrix.smul_apply, V_cK_eq_V_inv_neg, toT_cK_eq_inv, map_inv D.toΓ]
  · rw [MatRep.map_apply, e, D.map_N _ hg, V_N _ _ hg, MonoidHom.map_one, one_smul]
    exact (algebraMap _ A).mapMatrix.map_one
  · rw [base_K1 q.φ_mem_K1, q.toT_eq_one_of_mem_decomposition (hq q) q.isDeep.isFrob.mem_D]; simp

variable (X η) in
theorem coord (g : D.GK) (h : g.1 ∈ D.K1) : ∃ u : A, IsUnit u ∧ (g.1 ∈ CommutatorKernelV D → u = 1) ∧ ∀ v, (rep X η).lin g v 0 = u * v 0 := by
  let χ : D.GK →* A := η.comp B.toGal * (algebraMap Ω A).toMonoidHom.comp ((Iwasawa.of X.Λbar).comp D.toΓ.toMonoidHom)
  refine ⟨χ g * θ X A (D.ξ 0 g), ((Group.isUnit _).map _).mul ((Group.isUnit _).map _), fun m => ?_, fun v => ?_⟩
  · rw [show χ g = 1 from congrArg Units.val (m.1.2 _ χ.toHomUnits), show D.ξ 0 g = 1 from congrArg Prod.fst (m.2 0)]; simp
  rw [MatRep.lin_apply, rep, MatRep.twist_apply, base_K1 h, ← diagonal_smul, mulVec_diagonal]
  exact congrArg (· * v 0) (mul_assoc _ _ _).symm

variable (X A) in def Gauss : Prop := ∀ x : Ω, x ≠ 0 → IsUnit (algebraMap Ω A x)

theorem splits_union (s : B.Splits Q) (s' : B.Splits Q') (h : ∀ q ∈ Q', q.w ∉ primes D.K (marksK Q)) : B.Splits (Q ∪ Q') := by
  refine ⟨?_, Finset.forall_mem_union.2 ⟨s.2, s'.2⟩⟩
  simp only [Finset.forall_mem_union]
  exact ⟨fun q m => ⟨s.1 q m, fun r n e => (h r n (Set.mem_iUnion.2 ⟨⟨q, m⟩, e⟩)).elim⟩,
    fun q m => ⟨fun r n ⟨g, k, e⟩ => (h q m (Set.mem_iUnion.2 ⟨⟨r, n⟩, g⁻¹, inv_mem k, inv_smul_eq_iff.2 e.symm⟩)).elim, s'.1 q m⟩⟩

theorem tame (a : Adm B S) : Rep.Tame D.K S := ⟨D.p_ne_two, D.E.complex.mono D.K_le_E, a.level, a.tame⟩

namespace Gauss
variable (G : Gauss X A) (η)
include G

theorem char : (p : A) = 0 := by rw [← map_natCast (algebraMap Ω A), CharP.cast_eq_zero, RingHom.map_zero]

theorem near : D.Near (⊥ : D.Pt X) ((rep X η).base 𝕜) := by
  have : CharP 𝕜 p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by rw [← map_natCast (algebraMap A 𝕜), G.char, RingHom.map_zero])
  obtain ⟨n, e⟩ := B.exists_pow_toGal_eq_one
  have := (near_VΓ (y := (⊥ : D.Pt X)) ((algebraMap A 𝕜).comp (algebraMap Ω A)) fun x h => by_contra fun n => ((G x n).map (algebraMap A 𝕜)).ne_zero h).twist_ω
    (χ := ((algebraMap A 𝕜).toMonoidHom.comp η).toHomUnits.comp B.toGal) fun g m => Units.ext <| (iterateFrobenius 𝕜 p n).injective <| by
      simpa [iterateFrobenius_def] using congr(algebraMap A 𝕜 (η $(e g m)))
  exact (congrArg _ (MonoidHom.ext fun g => Matrix.ext fun i j => (algebraMap A 𝕜).map_mul (η (B.toGal g)) ((D.VΓ X).base A g i j))).mpr this

variable (a : Adm B S)
include a

theorem lined (s : B.Splits Q) : (rep X η).Lined Ω (D.side true) S (S \ (D.side true).P) (marksK Q) (baseFieldRows A Q) :=
  (isTw X η a).linedK _ s fun q _ j hj => by
    have := G ((D.θtw X D.Γ (D.ξ j q.φ)).1 - 1) (by simpa [θtw] using simple_iff.1 (simple_bot (X := X) q) j hj)
    rwa [RingHom.map_sub, RingHom.map_one] at this

theorem reg : Rep.Point.TotReg Ω ((rep X η).base 𝕜) S := ⟨(tame a).complex, a.level, (isTw X η a).rep.base _, fun w m => by
  have U := memOpenSet_bot (D := D) (X := X)
  have : D.NoInv (⊥ : D.Pt X) w := (em (w ∈ pPlaces p)).elim (U.noInv w) fun n => (harmless_bot.2 (a.good w ⟨m, n⟩)).noInv
  exact ⟨(G.near η).localInv_eq_bot this le_rfl, ((G.near η).tate Ω).localInv_eq_bot this le_rfl⟩⟩

variable {η} {c : Fin (rK D) → Chain D.K A (ZMod p)} (hc : Indep (Iwasawa X.Λbar D.Γ) (rep X η) c)
include hc

theorem chart (s : B.Splits Q) : ∃ Q' ⊇ Q, B.Splits Q' ∧ ∀ Q'' ⊇ Q', B.Splits Q'' → ∀ N : Mod X Q'' S η, ∃ J, IsUnit (N.num (marksK Q'') (baseFieldRows A Q'') c J) := by
  have hy := memOpenSet_bot (D := D) (X := X)
  obtain ⟨x, 𝓕, h𝓕, hsim⟩ := hy.exists_generic
  have hn := G.near η
  have r := G.reg η a
  have h𝒞 : ((rep X η).base 𝕜).SeesPairs Ω S {m | ∃ q : D.Probe, q.w ∉ S ∪ primes D.K (marksK Q) ∧ q.toMarked = m} (Pi.single 0 1) := by
    intro T hT _ h hh h' hh' n n'
    obtain ⟨q, a, b, c, d, e⟩ := h𝓕.exists ((h𝓕.notMem (balanced_relaxed (G.lined η a s).bal (marksK Q)).level.toIsPrimeSet).and ((h𝓕.notMem hT.toIsPrimeSet).and
      ((h𝓕.eventually_line hsim hn).and ((h𝓕.detectK hy hn a.level.toIsPrimeSet hh fun ⟨v, e⟩ => n ⟨v, congrFun e.symm⟩).and
        (h𝓕.detectK hy (hn.tate Ω) a.level.toIsPrimeSet hh' fun ⟨v, e⟩ => n' ⟨v, congrFun e.symm⟩)))))
    refine ⟨_, ⟨q, a, rfl⟩, q.isDeep, b, ?_⟩
    rw [R.Red.inK_frobenius]
    exact ⟨c.1, by simpa using d, _, c.2, by simpa using e⟩
  have hc' := hc.map (.id Ω) (algebraMap A 𝕜) fun _ => rfl
  obtain ⟨n, P, hP, new, line, kill⟩ := Rep.SelmerVanishing.of_indep h𝒞 D.p_ne_two D.K_le_E a.level r.rep
    (eq_bot_iff.2 fun v h => hn.eq_zero_of_fixed hy ⊤ fun g _ => h g) (fun v m => (r.inv v m).2) hc'
  choose q hq e using hP
  obtain rfl : (fun i => (q i).toMarked) = P := funext e
  refine ⟨Q ∪ Finset.univ.image q, Finset.subset_union_left, splits_union s ⟨?_, fun q _ => q.split_of_isAnticyclotomic a.anti⟩
    (Finset.forall_mem_image.2 fun i _ m => hq i (.inr m)), fun Q' le s N => ?_⟩
  · simp only [Finset.forall_mem_image]
    exact fun i _ j _ ⟨g, hg, h⟩ => congrArg q (new.inj i j g hg h)
  let e : Fin n ↪ Q' := ⟨fun i => ⟨q i, le (by simp)⟩, fun i j h => new.inj i j 1 (one_mem _) (by simp [Subtype.mk.inj h])⟩
  have L := G.lined η a s
  obtain ⟨M⟩ := Rep.nonempty_lModel (hS := tame a) (hQ := (L.comp e).new) (hW := L.rep) (hℓ := (L.comp e).line)
  obtain ⟨u, hu⟩ := GModel.num_comp (hS := tame a) (hQ := L.new) (hW := L.rep) (hℓ := L.line) e N M
  obtain ⟨M', hM⟩ := M.exists_map (balanced_relaxed L.bal _).level (Rep.PluckerModels.stable_tame a.level) (fun _ h => .inl h.1) (L.rep.mono Set.subset_union_left)
    (.id Ω) (algebraMap A 𝕜) fun _ => rfl
  refine ⟨Finset.univ.map e, ?_⟩
  rw [hu c (Rep.Point.mem_cycles_of_indep hc), Rep.Point.num_eq]
  refine u.isUnit.mul ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 ((hM _).symm.trans_ne ?_))
  refine (congrArg M'.det (funext ?_)).trans_ne (((r.isDet M').ne_zero_iff _ (Rep.Point.rows_closed r.rep new line (Rep.Point.mem_cycles_of_indep hc') .univ)).2
    fun h m z => kill h m (fun i => z (.inl i)) fun i => by simpa [Rep.Point.rows] using z (.inr i))
  rintro (i | i); · rfl
  simp only [Rep.Point.rows, Function.comp_apply, Sum.elim_inr, Rep.Chain.map, Finsupp.mapRange_single]
  exact congrArg (Finsupp.single _) (funext fun j => by simp [baseFieldRows, Pi.single_apply])

theorem values (hT : IsPrimeSet D.K T) {h : Fin (rK D) → D.GK → ZMod p → A} (hh : ∀ i, h i ∈ (rep X η).cocycles Ω T)
    (dual : ∀ j i, Rep.Point.ev (c i) (h j) = if i = j then 1 else 0) : ∃ Z : Set (Fin (rK D) → A), Submodule.span A Z = ⊤ ∧
    (∀ x ∈ Z, ∀ y ∈ Z, x + x - y ∈ Z) ∧ ∀ z ∈ Z, ∃ q : D.Probe, q.w ∉ T ∧ ∃ u, ∀ i, u * h i q.φK 0 = z i := by
  have hy := memOpenSet_bot (D := D) (X := X)
  obtain ⟨x, hx⟩ := hy.axis
  obtain ⟨u, hu, dir⟩ := exists_dir x
  have hF : u * D.c ∈ D.F := mul_mem (D.K_le_F (D.K1_le_K hu.1)) D.c_mem_F
  obtain ⟨ι, hι⟩ : ∃ ι : CommutatorKernelV D →* D.GK, ∀ γ, (ι γ).1 = γ := ⟨Subgroup.inclusion fun _ h => D.K1_le_K h.1.1, fun _ => rfl⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : CommutatorKernelV D →* CommutatorKernelV D, ∀ γ, (Θ γ).1 = u * D.c * γ * (u * D.c)⁻¹ := ⟨((MulAut.conj (u * D.c)).toMonoidHom.comp (CommutatorKernelV D).subtype).codRestrict _
    fun γ => ⟨conj_mem_Ab hF γ.2.1, fun j => (wt_outer hu.1 γ.2.1.1 j).trans (inv_eq_one.2 (γ.2.2 _))⟩, fun _ => rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : D.GK, ∀ γ, (ι γ * (ι (Θ γ) * m)).1 = (γ.1 * u * D.c) ^ 2 :=
    ⟨⟨(u * D.c) ^ 2, D.K1_le_K (sq_mem_K1 (by simpa using hu.1))⟩, fun γ => by simp only [Subgroup.coe_mul, hι, hΘ, sq]; group⟩
  have add (i γ g) : h i (ι γ * g) 0 = h i (ι γ) 0 + h i g 0 := by
    have m : (ι γ).1 ∈ CommutatorKernelV D := hι γ ▸ γ.2
    obtain ⟨u, -, one, e⟩ := coord X η _ m.1.1
    rw [(hh i).mul, Pi.add_apply, e, one m, one_mul]
  refine ⟨Set.range fun γ i => h i (ι γ * (ι (Θ γ) * m)) 0, span_top fun b z i => ?_, ?_, ?_⟩
  · let k : D.GK → ZMod p → 𝕜 := ∑ i, b i • fun g => algebraMap A 𝕜 ∘ h i g
    have mul (x y) : k (x * y) = k x + ((rep X η).base 𝕜).lin x (k y) := by
      simp only [k, Finset.sum_apply, Pi.smul_apply, map_sum, LinearMap.map_smul, ← Finset.sum_add_distrib, ← smul_add]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun j => ?_)
      rw [(hh i).mul]; exact (RingHom.map_add _ _ _).trans (congrArg _ (RingHom.map_mulVec _ _ _ _))
    have : k ∈ LinearMap.range (cobd ((rep X η).base 𝕜).lin) := by_contra fun n => by
      obtain ⟨ℱ, _, -, inf⟩ := exists_filter (CommutatorKernelV D)
      obtain ⟨γ, e⟩ := (eventually_detect hy (G.near η) le_rfl D.Kω_le_K mul n inf hu.1).exists
      exact e _ (hm γ) (by simpa [k] using z _ ⟨γ, rfl⟩)
    have := Rep.Point.ev_eq_zero (Rep.Point.cycles_le_closed (Rep.map_mem_cycles (Rep.Point.mem_cycles_of_indep hc i) (algebraMap A 𝕜))) this
    have e (j) : Rep.Point.ev ((c i).map (algebraMap A 𝕜)) (fun g => algebraMap A 𝕜 ∘ h j g) = algebraMap A 𝕜 (Rep.Point.ev (c i) (h j)) := by
      rw [Rep.Point.ev_apply, Rep.Point.ev_apply, Rep.Chain.map, Finsupp.sum_mapRange_index (by simp), map_finsuppSum]
      exact Finsupp.sum_congr fun _ _ => (RingHom.map_dotProduct _ _ _).symm
    simp only [k, map_sum, LinearMap.map_smul, e, dual] at this
    simpa using this
  · rintro _ ⟨γ, rfl⟩ _ ⟨δ, rfl⟩
    obtain ⟨γ, rfl⟩ := mul_right_surjective δ γ
    exact ⟨γ * (γ * δ), funext fun i => by simp only [Pi.add_apply, Pi.sub_apply, MonoidHom.map_mul, mul_assoc, add]; ring⟩
  rintro _ ⟨γ, rfl⟩
  have ab := mul_mem γ.2.1 hu
  have sub : T ⊆ primesOf D.Kc.toSubgroup T := fun w hw => ⟨w, hw, 1, one_mem _, one_smul _ _⟩
  obtain ⟨q, new, -, t, ht, r, hr, ram, eq⟩ := exists_over ab.1 (ab.2 _ ((eps p).toMonoidHom.comp (Subgroup.subtype _))) (fun j hj => by
    have w (j) : D.ξ j (γ.1 * u) = D.ξ j u := congrArg Prod.fst (show D.wt j _ = D.wt j u by rw [wt_mul_K1 _ (D.K1_le_K γ.2.1.1) hu.1, γ.2.2, one_mul])
    obtain ⟨k, hk, e⟩ := dir j hj
    rw [w, w, e]; exact fun h => hx ((IsMulTorsionFree.zpow_eq_one_iff_left hk).1 h ▸ one_mem _)) (isPrimeSet_primesOf _ hT.finite)
  obtain ⟨_, ⟨v, rfl⟩, -, hv⟩ := coord X η ⟨t, D.K1_le_K ht⟩ ht
  refine ⟨q, fun m => new (sub m), v⁻¹.1, fun i => v.inv_mul_eq_iff_eq_mul.2 ?_⟩
  rw [← hm] at eq
  beta_reduce
  generalize ι γ * (ι (Θ γ) * m) = g at eq ⊢
  have e : q.φK * ⟨t, D.K1_le_K ht⟩ = ⟨t, D.K1_le_K ht⟩ * (g * ⟨r, D.K1_le_K hr⟩) := Subtype.ext (eq_mul_inv_iff_mul_eq.1 eq)
  have r0 : h i ⟨r, D.K1_le_K hr⟩ = 0 := IsContCocycle.ramKer (hh i) hT.stable (ramKer_mono le_rfl sub ram)
  replace e := congr(h i $e 0)
  rw [(hh i).mul, (hh i).mul, (hh i).mul, r0, LinearMap.map_zero, add_zero, Pi.add_apply, Pi.add_apply, hv, MatRep.lin_apply, (isTw X η a).map_φ, mulVec_diagonal, add_comm] at e
  simpa using e

end Gauss
end ArtinSoluble.L.LagrangianBundles.Tr.Iso
