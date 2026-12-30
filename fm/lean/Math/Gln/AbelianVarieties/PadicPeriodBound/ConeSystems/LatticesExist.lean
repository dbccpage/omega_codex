import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConeSystemLemmas
import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.GradedLattices

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open Classical
section
variable {F k : Type} [Field F] [Field k] (W : LeveledPartitionPartyModel F) (ρ : FieldMatrixRepresentation F k) (ι : Type) [Fintype ι] [Nonempty ι]
def StableSubobject : Type := {S : W.M.Sub (ι × ρ.B) // ρ.Stb S}
namespace StableSubobject
omit [Nonempty ι] in
@[reducible] def lat : Lattice (StableSubobject W ρ ι) := Subtype.lattice
  (fun _ _ h h' α => by rw [Sub.map_sup]; exact sup_le_sup (h α) (h' α))
  (fun _ _ h h' α => (Sub.map_inf_le _ _ _).trans (inf_le_inf (h α) (h' α)))
instance : RkLat (StableSubobject W ρ ι) :=
  let c := (card (ι × ρ.B) : ℝ)⁻¹
  letI := lat W ρ ι
  letI : BoundedOrder (StableSubobject W ρ ι) :=
    { top := ⟨⊤, fun _ => le_top⟩, le_top := fun a => (le_top : a.1 ≤ ⊤)
      bot := ⟨⊥, fun _ => (Sub.map_bot _).le⟩, bot_le := fun a => (bot_le : ⊥ ≤ a.1) }
  letI : ValLat (StableSubobject W ρ ι) :=
    { val := fun a => c * lg a.1
      modular := fun a b => by
        change c * lg (a.1 ⊔ b.1) + c * lg (a.1 ⊓ b.1) = _
        rw [← mul_add, length_modular₂, mul_add]
      strict := fun a b h => mul_lt_mul_of_pos_left (length_strictMono h) (weightAux _).2
      up := fun a h _ => ⟨⟨⨆ n, (a n).1, fun α => Sub.map_le_iff.2 (iSup_le fun n => Sub.map_le_iff.1
          (((a n).2 α).trans (le_iSup (fun n => (a n).1) n)))⟩, le_iSup fun n => (a n).1,
        (RkLat.tendsto_val_iSup (a := fun n => (a n).1) h).const_mul c⟩
      down := fun a h _ => ⟨⟨⨅ n, (a n).1, fun α => le_iInf fun n =>
          (Sub.map_mono _ (iInf_le (fun n => (a n).1) n)).trans ((a n).2 α)⟩, iInf_le fun n => (a n).1,
        (RkLat.tendsto_val_iInf (a := fun n => (a n).1) h).const_mul c⟩ }
  RkLat.ofValLat _ (by change c * lg ⊥ = 0; rw [length_bot₂, mul_zero])
def e : BoundedLatticeHom (StableSubobject W ρ ι) (W.M.Sub (ι × ρ.B)) := ⟨⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, rfl⟩
theorem mass_one : mass (StableSubobject W ρ ι) = 1 := by
  change (card (ι × ρ.B) : ℝ)⁻¹ * lg (⊤ : W.M.Sub _) = 1
  rw [length_top_eq, W.mass, mul_one, inv_mul_cancel₀ (Nat.cast_ne_zero.2 card_ne_zero)]
def rnV (g : GG Name) : LengthPreservingMonotoneMap (StableSubobject W ρ ι) (StableSubobject W ρ ι) where
  f := ⟨fun x => ⟨rn g x.1, x.2.rn g⟩, fun _ _ h => Hom.mono _ h⟩
  hv x := congrArg (_ * ·) (W.act_length g _ x.1)
  ht := Subtype.ext (Hom.app_top _)
def piV (ν : Type) [Fintype ν] [Nonempty ν] : LengthPreservingMonotoneMap (FamT (weightAux ν) ν (StableSubobject W ρ ι)) (StableSubobject W ρ (ι × ν)) where
  f := ⟨fun x => ⟨piS fun q => (x q).1, FieldMatrixRepresentation.stable_productSub fun q => (x q).2⟩, fun _ _ h => productSub_mono h⟩
  hv x := by
    change (card ((ι × ν) × ρ.B) : ℝ)⁻¹ * lg (piS _) = (card ν : ℝ)⁻¹ * ∑ q, (card (ι × ρ.B) : ℝ)⁻¹ * lg (x q).1
    rw [length_productSub, ← Finset.mul_sum]; simp only [card_prod, Nat.cast_mul, mul_inv]; ring
  ht := Subtype.ext (top_unique fun _ _ => mem_piS.2 fun _ => trivial)
def cpV (ν : Type) [Fintype ν] [Nonempty ν] (s : ν → GG Name) : LengthPreservingMonotoneMap (StableSubobject W ρ ι) (StableSubobject W ρ (ι × ν)) := (piV W ρ ι ν).comp
  ((famV (P := fun _ => ν) (fun _ q => rnV W ρ ι (s q)) 0).comp (diag (fun _ => ν) (fun _ => StableSubobject W ρ ι) 0))
def dsV : LengthPreservingMonotoneMap (FamT (weightAux ι) ι (W.M.Sub Unit)) (StableSubobject W ρ ι) where
  f := ⟨fun x => ⟨HarderNarasimhan.directSumSub fun p => x p.1, ρ.stable_directSum x⟩, fun _ _ h => subobjectDirectSum_mono fun p => h p.1⟩
  hv x := by
    change (card (ι × ρ.B) : ℝ)⁻¹ * lg (HarderNarasimhan.directSumSub _ : W.M.Sub _) = (card ι : ℝ)⁻¹ * ∑ q, lg (x q)
    have : (card ρ.B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
    rw [Gr.length_subobjectDirectSum, Fintype.sum_prod_type_right]
    simp only [card_prod, Nat.cast_mul, mul_inv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_assoc, inv_mul_cancel_left₀ this]
  ht := Subtype.ext subobjectDirectSum_top
def grV (d : ι → ℕ) (s : ι → GG Name) : LengthPreservingMonotoneMap (StableSubobject W ρ ι) (StableSubobject W ρ ι) :=
  if h : ∀ a a', d a = d a' → s a = s a' then
    let f : StableSubobject W ρ ι →o StableSubobject W ρ ι := ⟨fun x => ⟨grS (fun p => d p.1) (fun p => s p.1) x.1, fun α =>
      (graded_map_le (fun _ _ => h _ _) (ρ.tri (t := diagonal fun _ => α) fun a c => by by_cases e : a = c <;> simp [e])
        fun _ _ n => congrArg s (by_contra fun e => ρ.m_ne n (diagonal_apply_ne _ e))).trans (graded_mono₂ (x.2 α))⟩, fun _ _ l => graded_mono₂ l⟩
    have hv : ∀ x, val (f x) = val x := fun _ => congrArg (_ * ·) (length_gradedSubobject fun _ _ => h _ _)
    ⟨f, hv, RkLat.eq_top_of_val (hv ⊤).ge⟩
  else ⟨OrderHom.id, fun _ => rfl, rfl⟩
end StableSubobject
end
theorem share_le {n m r β l l' : ℝ} (hn : 0 < n) (hm : 0 < m) (hβ : 0 < β) (a : r ≤ n) (a' : r ≤ m) (l0 : 0 ≤ l') (c : l' ≤ m * β)
    (c₁ : l' ≤ l) (c₂ : l ≤ l' + (n - r) * β) : |(m * β)⁻¹ * l' - (n * β)⁻¹ * l| ≤ (n + m - 2 * r) / n := by
  obtain ⟨u, rfl⟩ : ∃ u, l' = u * (m * β) := ⟨l' / (m * β), by field_simp⟩
  obtain ⟨v, rfl⟩ : ∃ v, l = v * β := ⟨l / β, by field_simp⟩
  have u0 : 0 ≤ u := nonneg_of_mul_nonneg_left l0 (mul_pos hm hβ)
  have u1 : u ≤ 1 := (mul_le_iff_le_one_left (mul_pos hm hβ)).1 c
  have d₁ : u * m ≤ v := le_of_mul_le_mul_right (by linarith) hβ
  have d₂ : v ≤ u * m + (n - r) := le_of_mul_le_mul_right (by linarith) hβ
  rw [show (m * β)⁻¹ * (u * (m * β)) - (n * β)⁻¹ * (v * β) = (u * n - v) / n by field_simp, abs_div, abs_of_pos hn]
  refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hn.le <;> nlinarith

variable {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] (W : ∀ j, LeveledPartitionPartyModel (F j)) (rp : ∀ j, FieldMatrixRepresentation (F j) (k j)) (b : Base)
theorem IsQuasiIsomorphism₂.two {b : Base} {ι κ : ExponentialSizeIndexSets b} {θ : Mat k κ ι} (h : IsQuasiIsomorphism₂ θ) :
    ∀ᶠ j in (b.U : Filter ℕ), (card (ι.ι j) : ℝ) ≤ 2 * card (κ.ι j) ∧ (card (κ.ι j) : ℝ) ≤ 2 * card (ι.ι j) :=
  (Tendsto.eventually_lt_const one_half_pos h).mono fun j a => by
    have n : (0 : ℝ) < card (ι.ι j) := Nat.cast_pos.2 card_pos
    have c : ((θ j).rank : ℝ) ≤ card (ι.ι j) := Nat.cast_le.2 (rank_le_card_width _)
    have c' : ((θ j).rank : ℝ) ≤ card (κ.ι j) := Nat.cast_le.2 (rank_le_card_height _)
    rw [div_lt_iff₀ n] at a
    constructor <;> linarith
theorem nonempty_latticeSystem : Nonempty (StableSubobjectLattices W rp b) := by
  let T := fun (ι : ExponentialSizeIndexSets b) j => StableSubobject (W j) (rp j) (ι.ι j)
  choose N rk U using fun ι => RkLat.exists_ultra b.U (T ι) 1 fun j => (StableSubobject.mass_one _ _ _).le
  replace U := fun ι => (U ι).some
  let mp : ∀ {ι κ : ExponentialSizeIndexSets b} {j}, Matrix (κ.ι j) (ι.ι j) (k j) → T ι j →o T κ j := fun θ =>
    ⟨fun x => ⟨_, x.2.map θ⟩, fun _ _ h => Sub.map_mono _ h⟩
  have m : ∀ ι, mass (N ι) = 1 := fun ι =>
    tendsto_nhds_unique (U ι).tendsto_mass (tendsto_const_nhds.congr fun j => (StableSubobject.mass_one _ _ _).symm)
  have op : ∀ {ι κ} (θ : Mat k κ ι), IsQuasiIsomorphism₂ θ → ∃ f : LengthPreservingMonotoneMap (N ι) (N κ), ∀ x, f.f ((U ι).cls x) = (U κ).cls fun j => mp (θ j) (x j) := by
    intro ι κ θ h
    obtain ⟨f, hf, -⟩ := (U ι).exists_map (U κ) (fun j => mp (θ j)) 2 (h.two.mono fun j a => ⟨(mp _).monotone, fun x y l => by
      have d := d1_map (M := (W j).M) ((rp j).m (θ j)) y.1 x.1
      rw [ValLat.d1_of_le (Sub.map_mono ((rp j).m (θ j)) (show y.1 ≤ x.1 from l)), ValLat.d1_of_le (show y.1 ≤ x.1 from l)] at d
      have p := sub_nonneg.2 (subobject_length_mono (show y.1 ≤ x.1 from l))
      have n : (0 : ℝ) < card (ι.ι j × (rp j).B) := Nat.cast_pos.2 card_pos
      have n' : (0 : ℝ) < card (κ.ι j × (rp j).B) := Nat.cast_pos.2 card_pos
      refine (mul_sub _ _ _).symm.trans_le (((mul_le_mul ?_ d (sub_nonneg.2 (subobject_length_mono (Sub.map_mono _ l)))
        (mul_nonneg zero_le_two (inv_pos.2 n).le)).trans_eq (mul_assoc _ _ _)).trans_eq (congrArg _ (mul_sub _ _ _)))
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ n' n, card_prod, card_prod]
      push_cast
      nlinarith [a.1, (Nat.cast_nonneg (card (rp j).B) : (0 : ℝ) ≤ _)]⟩)
    have hv : ∀ x, val (f x) = val x := (U ι).surj.forall.2 fun x => by
      rw [hf]
      refine sub_eq_zero.1 (tendsto_nhds_unique (((U κ).tendsto_val _).sub ((U ι).tendsto_val x)) (squeeze_zero_norm (fun j => ?_) h))
      have := share_le (Nat.cast_pos.2 card_pos) (Nat.cast_pos.2 card_pos) (Nat.cast_pos.2 card_pos)
        (Nat.cast_le.2 (rank_le_card_width (θ j))) (Nat.cast_le.2 (rank_le_card_height (θ j))) (length_subobject_nonneg _)
        ((subobject_length_le_card _).trans_eq (by rw [card_prod, Nat.cast_mul])) (length_map_le₆ _ _) ((rp j).subobject_length_le_map_add_corank (θ j) (x j).1)
      rwa [← Nat.cast_mul, ← Nat.cast_mul, ← card_prod, ← card_prod] at this
    exact ⟨⟨f, hv, RkLat.eq_top_of_val ((m κ).trans ((hv ⊤).trans (m ι)).symm).le⟩, hf⟩
  choose opV hop using @op
  choose G rg g g₁ g₂ using fun (c : Chain) ι => PeriodBoundGradedLattices.Gd.ultra (U ι)
    (fun j i => (StableSubobject.dsV _ _ _).f fun _ => PeriodBoundGradedLattices.chn ((W j).F (c.x j)) (c.n j) i) (fun j => 2 * c.n j) fun j =>
      PeriodBoundGradedLattices.Gd.chain_map_valuation_map ((StableSubobject.dsV _ _ _).comp (diag ι.ι (fun j => (W j).M.Sub Unit) j)) (PeriodBoundGradedLattices.Gd.isChain_filtrationChain _ _ (c.pos j))
  exact ⟨{
    T := T, e := StableSubobject.e _ _ _, val_e := fun _ => rfl, range_e := fun _ _ => Subtype.range_val, mp := mp, e_mp := fun _ _ => rfl
    rnV := fun _ _ => StableSubobject.rnV _ _ _, e_rn := fun _ _ => rfl, piV := fun _ _ _ => StableSubobject.piV _ _ _ _, e_pi := fun _ => rfl
    cpV := fun _ _ _ => StableSubobject.cpV _ _ _ _, cp_eq := fun _ _ => rfl, dsV := fun _ _ => StableSubobject.dsV _ _ _, e_directSum := fun _ => rfl
    grV := fun _ _ => StableSubobject.grV _ _ _, e_gr := fun d s x h => by rw [StableSubobject.grV, dif_pos h]; rfl
    N := N, U := U, opV := opV, op_cls := hop, G := G, g := g, tendsto_pair_law := g₁, tendsto_gradedDistance := g₂ }⟩

end PeriodBoundConeSystems
