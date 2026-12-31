import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.GroupTheory.DoubleCosetMass.SubgroupDecomposition
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Unfolding.IndexCount
noncomputable section
open Classical Pointwise
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass (ms HasFiniteDoubleCosetSupport IsBiInvariant₂ hk ConjSubgroupOf)
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem isAdelicFamily_mul {g h : Fam ka K k} (hg : IsAdelicFamily g) (hh : IsAdelicFamily h) : IsAdelicFamily (g * h) :=
  (Set.Finite.union hg hh).subset fun V hV => by
    by_contra q
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at q
    exact hV (mul_mem q.1 q.2)

theorem torusPow_add (pi : P ka K → Kˣ) (a b : Fin k → B.HDiv ka K) : tp pi (a + b) = tp pi a * tp pi b :=
  funext fun _ => diagonalPower_add _ _ _

theorem unipotent_conj_torusPow_iff (pi : P ka K → Kˣ) (a : Fin k → B.HDiv ka K) {n : Fam ka K k} : Up ((tp pi a)⁻¹ * n * tp pi a) ↔ Up n := by
  have h := adelic_torus_power pi a
  refine and_congr ⟨fun q => ?_, fun q => isAdelicFamily_mul (isAdelicFamily_mul (isAdelicFamily_inv h) q) h⟩ (forall_congr' fun V => local_unipotent_conj_pow_iff _ _)
  simpa [mul_assoc] using isAdelicFamily_mul (isAdelicFamily_mul h q) (isAdelicFamily_inv h)

def FundamentalCoweightDivisor (k : ℕ) (V : P ka K) (j : ℕ) : Fin k → B.HDiv ka K := fun i => Finsupp.single V (if (i : ℕ) < j then 1 else 0)

theorem relIndex_conjSubgroup_coweight_step (H J : Subgroup (Fam ka K k)) (hH : ∀ n, n ∈ H ↔ Up n) (hJ : ∀ h, h ∈ J ↔ IsInPrincipalCongruenceLevel 0 h)
    (pi : P ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K)) (V : P ka K) (j : ℕ) (a : Fin k → B.HDiv ka K) :
    ConjSubgroupOf J H (tp pi (a + FundamentalCoweightDivisor k V j)) ≤ ConjSubgroupOf J H (tp pi a) ∧
      (ConjSubgroupOf J H (tp pi (a + FundamentalCoweightDivisor k V j))).relIndex (ConjSubgroupOf J H (tp pi a)) = Nat.card (Lo.κ V.1) ^ Nat.card (UpperRightBlockIndex k j) := by
  have hm : ∀ (g n : Fam ka K k) (L : Subgroup (Fam ka K k)), n ∈ MulAut.conj g • L ↔ g⁻¹ * n * g ∈ L := fun g n L => by
    simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  have hc : MulAut.conj (tp pi a) • H = H := by
    ext n; rw [hm, hH, hH, unipotent_conj_torusPow_iff]
  set w := tp pi (FundamentalCoweightDivisor k V j) with hw
  have cr : ∀ n, n ∈ MulAut.conj w • J ⊓ H ↔ n ∈ J ⊓ H ∧ ∀ a b : Fin k, (a : ℕ) < j → j ≤ b → V.1.valuation ((n V).val a b) < 1 := fun n => by
    simp only [Subgroup.mem_inf, hm, hJ, hH, kn_zero_iff_forall_mem_kx]
    rw [and_right_comm]
    refine and_congr_left fun hn => ?_
    have c := conj_mem_maximalCompact_iff₃ (hpi V) j (w := w V) (hn.2 V) (by simp [hw, tp, FundamentalCoweightDivisor])
    have o : ∀ V', V' ≠ V → (w⁻¹ * n * w) V' = n V' := fun V' q => by
      have : w V' = 1 := torusPow_eq_one_of_forall_eq_zero _ fun i => Finsupp.single_eq_of_ne q
      simp [this]
    refine ⟨fun h => ⟨fun V' => ?_, (c.1 (h V)).2⟩, fun h V' => ?_⟩
    · by_cases q : V' = V
      · exact q ▸ (c.1 (h V)).1
      · exact o V' q ▸ h V'
    · by_cases q : V' = V
      · exact q ▸ c.2 ⟨h.1 V, h.2⟩
      · exact (o V' q).symm ▸ h.1 V'
  have e1 : ConjSubgroupOf J H (tp pi (a + FundamentalCoweightDivisor k V j)) = (MulAut.conj (tp pi a) • (MulAut.conj w • J ⊓ H)).subgroupOf H := by
    rw [Subgroup.smul_inf, hc, Subgroup.inf_subgroupOf_right, smul_smul, ← map_mul, torusPow_add]
  have e2 : ConjSubgroupOf J H (tp pi a) = (MulAut.conj (tp pi a) • (J ⊓ H)).subgroupOf H := by
    rw [Subgroup.smul_inf, hc, Subgroup.inf_subgroupOf_right]
  rw [e1, e2]
  refine ⟨Subgroup.comap_mono (Subgroup.pointwise_smul_le_pointwise_smul_iff.2 fun n hn => ((cr n).1 hn).1), ?_⟩
  rw [Subgroup.relIndex_subgroupOf (by rw [Subgroup.smul_inf, hc]; exact inf_le_right), Subgroup.relIndex_pointwise_smul]
  let φ := (MonoidHom.mulSingle (fun _ : P ka K => GL (Fin k) K) V).comp (UnipotentRadicalHom V k j)
  have φV : ∀ x, φ x V = UnipotentRadicalHom V k j x := fun x => by simp [φ]
  have φ1 : ∀ x V', V' ≠ V → φ x V' = 1 := fun x V' q => Pi.mulSingle_eq_of_ne q _
  have φm : ∀ x, φ x ∈ J ⊓ H := fun x => by
    refine ⟨(hJ _).2 (kn_zero_iff_forall_mem_kx.2 fun V' => ?_), (hH _).2 ⟨adelic_mulSingle _ _, fun V' => ?_⟩⟩ <;> by_cases q : V' = V
    · rw [q, φV]; exact unipotentRadicalHom_mem_kx _ _ _
    · rw [φ1 _ _ q]; exact one_mem _
    · rw [q, φV]; exact up_unipotentRadicalHom _ _ _
    · rw [φ1 _ _ q]; exact fun a b _ => Matrix.one_apply
  rw [DoubleCosetMass.relIndex_eq_index_comap φ _ _ φm]
  · let ρ : Multiplicative (UpperRightBlockIndex k j → V.1) →* Multiplicative (UpperRightBlockIndex k j → Lo.κ V.1) :=
      AddMonoidHom.toMultiplicative ((IsLocalRing.residue V.1).toAddMonoidHom.compLeft _)
    have hs : Function.Surjective ρ := fun y => (IsLocalRing.residue_surjective (R := V.1)).comp_left y.toAdd
    have hk : (MulAut.conj w • J ⊓ H).comap φ = ρ.ker := by
      ext x
      have : x ∈ ρ.ker ↔ ∀ p, V.1.valuation (x.toAdd p : K) < 1 :=
        funext_iff.trans (forall_congr' fun p => (IsLocalRing.residue_eq_zero_iff _).trans (V.1.valuation_lt_one_iff _))
      rw [this, Subgroup.mem_comap, cr, φV]
      refine ⟨fun h p => ?_, fun h => ⟨φm x, fun a b p q => ?_⟩⟩
      · have := h.2 _ _ p.2.1 p.2.2
        rwa [unipotentRadicalHom_apply _ _ _ _ _ p.2] at this
      · rw [unipotentRadicalHom_apply _ _ _ _ _ ⟨p, q⟩]; exact h _
    rw [hk, Subgroup.index_ker, MonoidHom.range_eq_top.2 hs, Subgroup.card_top]
    exact Nat.card_fun
  · intro n hn
    obtain ⟨x, hx⟩ := exists_unipotentRadicalHom_mul_block_eq_zero V j (((hH _).1 (inv_mem hn.2)).2 V) (kn_zero_iff_forall_mem_kx.1 ((hJ _).1 hn.1) V)
    refine ⟨x, (cr _).2 ⟨mul_mem (φm x) hn, fun a b p q => ?_⟩⟩
    rw [Pi.mul_apply, φV, hx a b p q]
    simp

theorem modulusDegree_add (a b : Fin (k + 1) → B.HDiv ka K) : de (a + b) = de a + de b := by
  have : ∀ D E : B.HDiv ka K, (D + E).deg = D.deg + E.deg := fun D E =>
    Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
  simp only [de, Pi.add_apply, this, mul_add, Finset.sum_add_distrib]

theorem modulusDegree_coweight (V : P ka K) (j : ℕ) : de (FundamentalCoweightDivisor (k + 1) V j) = (V.deg * Nat.card (UpperRightBlockIndex (k + 1) j) : ℕ) := by
  rw [Nat.cast_mul, card_upperRightBlockIndex, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FundamentalCoweightDivisor, B.HDiv.deg, Finsupp.sum_single_index (zero_mul _)]
  ring

theorem eq_zpow_mul_of_fundamentalCoweight_recursion (m : (Fin (k + 1) → B.HDiv ka K) → Om) (q : Om) (hq : q ≠ 0)
    (h : ∀ V j a, m (a + FundamentalCoweightDivisor (k + 1) V j) = q ^ de (FundamentalCoweightDivisor (k + 1) V j) * m a) (a) : m a = q ^ de a * m 0 := by
  have d0 : de (0 : Fin (k + 1) → B.HDiv ka K) = 0 := by simp [de, B.HDiv.deg]
  let S : AddSubgroup (Fin (k + 1) → B.HDiv ka K) :=
    { carrier := {w | ∀ a, m (a + w) = q ^ de w * m a}
      zero_mem' := fun a => by simp [d0]
      add_mem' := fun {x y} hx hy a => by rw [← add_assoc, hy, hx, modulusDegree_add, zpow_add₀ hq]; ring
      neg_mem' := fun {x} hx a => by
        have := hx (a + -x)
        rw [neg_add_cancel_right] at this
        rw [this, ← mul_assoc, ← zpow_add₀ hq, ← modulusDegree_add, neg_add_cancel, d0, zpow_zero, one_mul] }
  have : a ∈ S := by
    rw [← Finset.univ_sum_single a]
    refine sum_mem fun i _ => ?_
    induction a i using Finsupp.induction_linear with
    | zero => rw [Pi.single_zero]; exact zero_mem _
    | add f g hf hg => rw [Pi.single_add]; exact add_mem hf hg
    | single V n =>
      convert zsmul_mem (sub_mem (show _ ∈ S from h V (i + 1)) (show _ ∈ S from h V i)) n using 1
      funext b
      simp only [FundamentalCoweightDivisor, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> first | omega | simp
  simpa using this 0

theorem unipotent_volume_of_parts : DoubleCosetMass.M0 → G0 → G1 → UnipotentGroupFacts → DoubleCosetMass.MassOrbitDecomposition → DoubleCosetMass.MassLevelChange → T0 → T3 → UnipotentQuotientVolume := by
  intro m0 g0 g1 na ob lv t0 _ ka K Om _ _ _ _ gen K0 om ψ k fr
  have := fr.1
  have := fr.2.2.1
  obtain ⟨ga, -, gc⟩ := g0 ka K Om gen K0 om ψ (k + 1) fr
  obtain ⟨-, nb, nc⟩ := na ka K Om gen K0 om ψ k fr
  obtain ⟨H, hH', -, hfin⟩ := nc 0
  have T := t0 ka K Om gen K0 om ψ (k + 1) fr
  have hH : ∀ n, n ∈ H ↔ Up n := fun n => (hH' n).trans (and_iff_left fun _ _ _ _ h => absurd h (Nat.not_lt_zero _))
  have hJ := (gc 0 le_rfl).1
  set Γ := cG ka (UpperUnitriangularSubgroup₂ (k + 1) K)
  set J := AdelicCongruenceSubgroup (k + 1) (0 : B.HDiv ka K)
  have hΓ : Γ ≤ H := (Subgroup.closure_le _).2 (by rintro _ ⟨γ, hγ, rfl⟩; exact (hH _).2 (nb γ hγ).1)
  have hΓ' : Γ ≤ cG ka ⊤ := Subgroup.closure_mono (Set.image_mono fun _ _ => trivial)
  have st : ∀ g, IsAdelicFamily g → Finite (DoubleCosetMass.DoubleCosetStabilizer Γ J g) := fun g hg => by
    have := ((gc 0 le_rfl).2.2.1 g hg).1
    exact Finite.of_injective (β := DoubleCosetMass.DoubleCosetStabilizer (cG ka ⊤) J g) (fun x => ⟨⟨x.1.1, hΓ' x.1.2⟩, x.2⟩) fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : DoubleCosetMass.DoubleCosetStabilizer (cG ka ⊤) J g => z.1.1) h))
  have dc : ∀ g, IsAdelicFamily g → Finite (DoubleCosetMass.DoubleCosetQuotient₃ (Γ.subgroupOf H) (ConjSubgroupOf J H g)) := fun g hg => hfin 0 g le_rfl hg
  have f1 : ∀ g, IsAdelicFamily g → HasFiniteDoubleCosetSupport (Γ.subgroupOf H) (ConjSubgroupOf J H g) (1 : H → Om) := fun g hg =>
    DoubleCosetMass.hasFiniteDoubleCosetSupport_one_subgroupOf _ _ _ _ (dc g hg) fun n hn => st _ (isAdelicFamily_mul ((hH n).1 hn).1 hg)
  obtain ⟨c, c0, hc⟩ := DoubleCosetMass.exists_pos_rat_mass_one_eq _ _ (f1 1 (adelic_of_finite_support ∅ fun _ _ => rfl))
  refine ⟨c, c0, fun pi N d F hpi hA hL => ?_⟩
  obtain ⟨hN, hi, -⟩ := gc N hA.1
  have hJ' : AdelicCongruenceSubgroup (k + 1) N ≤ J := fun h hh => (hJ h).2 (kn_zero_iff_forall_mem_kx.2 fun V => ((hN h).1 hh V).1)
  have adt := adelic_torus_power (k := k + 1) pi
  have ad3 : ∀ g, IsAdelicFamily g → ∀ n ∈ H, ∀ h ∈ J, IsAdelicFamily (n * g * h) := fun g hg n hn h hh =>
    isAdelicFamily_mul (isAdelicFamily_mul ((hH n).1 hn).1 hg) (ad_of_kn ((hJ h).1 hh))
  have tri : ∀ a, ∀ n ∈ H, ∀ h ∈ J, Tri (n * tp pi a * h) a := fun a n hn h hh =>
    ((T _ (ad3 _ (adt a) n hn h hh)).2 a pi hpi).1.2 ⟨n, h, (hH n).1 hn, (hJ h).1 hh, rfl⟩
  have ex : ∀ g, IsAdelicFamily g → ∃ a, ∃ n ∈ H, ∃ h ∈ J, g = n * tp pi a * h := fun g hg => by
    obtain ⟨a, ha, -⟩ := (T g hg).1
    obtain ⟨n, h, hn, hh, e⟩ := ((T g hg).2 a pi hpi).1.1 ha
    exact ⟨a, n, (hH n).2 hn, h, (hJ h).2 hh, e⟩
  have ct : ∀ a, ∀ n ∈ H, ∀ h ∈ J, cut d F (n * tp pi a * h) = if hd a (k + 1) = d then F (tp pi a * h) else 0 := fun a n hn h hh => by
    have A := ad3 _ (adt a) n hn h hh
    have D := ((T _ A).2 a pi hpi).2 (tri a n hn h hh)
    refine if_congr ⟨fun q => (ga _ _ A A).2.1.unique D q.2, fun q => ⟨A, q ▸ D⟩⟩ ?_ rfl
    rw [mul_assoc, hL _ _ ((hH n).1 hn) (by simpa using ad3 _ (adt a) 1 (one_mem _) h hh)]
  have ct1 : ∀ a, ∀ h ∈ J, cut d F (tp pi a * h) = if hd a (k + 1) = d then F (tp pi a * h) else 0 := fun a h hh => by
    rw [← ct a 1 (one_mem _) h hh, one_mul]
  have ht : ∀ a b, ∀ n ∈ H, ∀ h ∈ J, tp pi b = n * tp pi a * h → a = b := fun a b n hn h hh e =>
    (T _ (adt b)).1.unique (e ▸ tri a n hn h hh) (by simpa using tri b 1 (one_mem _) 1 (one_mem _))
  have hs : ∀ g, cut d F g ≠ 0 → ∃ a, ∃ n ∈ H, ∃ h ∈ J, g = n * tp pi a * h := fun g hg =>
    ex g (by by_contra q; exact hg (if_neg fun r => q r.1))
  have hf : IsBiInvariant₂ H (AdelicCongruenceSubgroup (k + 1) N) (cut d F) := fun g n hn h hh => by
    by_cases hg : IsAdelicFamily g
    · obtain ⟨a, n', hn', h', hh', rfl⟩ := ex g hg
      rw [show n * (n' * tp pi a * h') * h = n * n' * tp pi a * (h' * h) by group,
        ct a _ (mul_mem hn hn') _ (mul_mem hh' (hJ' hh)), ct a _ hn' _ hh',
        ← hA.2 (tp pi a * h') (by simpa using ad3 _ (adt a) 1 (one_mem _) h' hh') 1 (one_mem _) h ((hN h).1 hh),
        show (cst 1 : Fam ka K (k + 1)) = 1 from rfl, one_mul, mul_assoc]
    · refine (if_neg fun r => hg ?_).trans (if_neg fun r => hg r.1).symm
      simpa [mul_assoc] using ad3 _ r.1 _ (inv_mem hn) _ (inv_mem (hJ' hh))
  have hm := eq_zpow_mul_of_fundamentalCoweight_recursion (fun a => ms (Γ.subgroupOf H) (ConjSubgroupOf J H (tp pi a)) (1 : H → Om)) (Nat.card ka)
    (Nat.cast_ne_zero.2 Nat.card_pos.ne') fun V j a => by
      obtain ⟨s1, s2⟩ := relIndex_conjSubgroup_coweight_step H J hH hJ pi hpi V j a
      rw [((g1 ka K Om gen K0 om ψ k fr).1 V (pi V) (hpi V)).1, ← pow_mul] at s2
      rw [((lv H Om _ _ _ s1 (s2 ▸ pow_ne_zero _ Nat.card_pos.ne') 1).1 (f1 _ (adt a))).2, s2, modulusDegree_coweight,
        zpow_natCast, Nat.cast_pow]
  have t1 : tp pi (0 : Fin (k + 1) → B.HDiv ka K) = 1 := funext fun V => torusPow_eq_one_of_forall_eq_zero _ fun _ => rfl
  simp only [t1, hc] at hm
  refine ⟨(DoubleCosetMass.hasFiniteDoubleCosetSupport_iff_finite lv Γ H _ J hΓ hJ' hi (tp pi) ht (fun a => dc _ (adt a))
    (fun a n hn h hh => st _ (ad3 _ (adt a) n hn h hh)) _ hf hs).trans (iff_of_eq (congrArg _ ?_)), fun FF => ?_⟩
  · ext a
    constructor
    · rintro ⟨h, hh, q⟩
      rw [ct1 a h hh, ite_ne_right_iff] at q
      exact ⟨q.1, h, (hJ h).1 hh, q.2⟩
    · rintro ⟨p, h, hh, q⟩
      exact ⟨h, (hJ h).2 hh, by rwa [ct1 a h ((hJ h).2 hh), if_pos p]⟩
  · rw [DoubleCosetMass.ms_eq_finsum_ms_subgroupOf_mul_hk m0 ob lv Γ H _ J hΓ hJ' hi (tp pi) ht (fun a => f1 _ (adt a)) _ hf hs FF, TorusDivisorSum, mul_finsum]
    refine finsum_congr fun a => ?_
    have : hk (AdelicCongruenceSubgroup (k + 1) N) J (cut d F) (tp pi a) = if hd a (k + 1) = d then hk (AdelicCongruenceSubgroup (k + 1) N) J F (tp pi a) else 0 := by
      unfold hk
      refine (finsum_congr fun y : _ ⧸ AdelicCongruenceSubgroup (k + 1) N => finsum_congr fun hy => ct1 a (Quotient.out y) hy).trans ?_
      split_ifs <;> simp
    rw [hm, this, finsum_eq_if]
    split_ifs
    · ring
    · simp
end PadicSections.G.FunctionFieldLanglands.B2
