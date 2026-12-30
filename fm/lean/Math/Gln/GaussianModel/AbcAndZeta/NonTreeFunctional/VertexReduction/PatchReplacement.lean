import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.PlaneGraphs.PlanarityCertificate
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.VertexReduction.Patches
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.VertexReduction.DegreeReduction
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.VertexReduction.BitLabellingCountsNetwork
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.Uncrossing.PatchLemma
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.VertexReduction.Defs
import Gln.ForMathlib.Circuit.PowerOfTwoBoundCost
later_mathlib

open Finset Circuit AddMonoidAlgebra
open Fintype (card)
open Matrix (vecCons)

namespace PlaneNet

open Weight

variable {A D : Type} [Fintype A] [Fintype D] {c e n m t X Y M β ℓ : ℕ}

abbrev labelAsName {Λ A L : Type} (z : Dart (Λ ⊕ A) × L) : Dart (Λ ⊕ L) :=
  renameEdges (fun _ => z.2) z.1

open VertexModel in
theorem FormsDiscs.exists_certified {N : ℕ} [NeZero N] [Nonempty D]
    {𝒮 : VertexModel (Fin (e + 1) ⊕ A) D} (discs : FormsDiscs 𝒮.darts)
    (small : ∀ K : Finset 𝒮.Site, ClosesInside (fun s : K => 𝒮.darts s) →
      ∑ s : K, (𝒮.darts s).length + e + 1 < N)
    (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4) {R : Type} [CommRing R] (entry : 𝒮.Site → R) :
    ∃ Valid : Unit × ShortList (Dart (Fin (e + 1) ⊕ A) × EdgeCertificate N) → Prop,
      FormsDiscs (fun s : 𝒮.LabelledSite Valid => s.vertex.2.val.map labelAsName) ∧
      ∀ x, (𝒮.labelled Valid).partitionFunction (entry ·.site) (labelledLegs x) =
        𝒮.partitionFunction entry (legLetters x) := by
  obtain ⟨k, named⟩ := discs.exists_rotation_isUniqueCertificate N
  let Valid (u : Unit × ShortList (Dart (Fin (e + 1) ⊕ A) × EdgeCertificate N)) :=
    PassesPlanarityTest ((u.2.val.map labelAsName).rotate (k (u.2.val.map Prod.fst)))
  refine ⟨Valid, formsDiscs_of_passes fun s => s.valid, fun x => ?_⟩
  have valid_iff {u w} {l : List _} (eq : u.2.val = l.map (label w)) :
      Valid u ↔ PassesPlanarityTest ((l.rotate (k l)).map (renameEdges w)) := by
    have renamed : u.2.val.map labelAsName = l.map (renameEdges w) := by simp [eq, labelAsName]
    simp only [Valid, renamed]
    simp [eq, Function.comp_def, List.map_rotate]
  have labels (K) (hK : K ∈ 𝒮.configurations (legLetters x)) :
      ∃! m, IsLabelling Valid (fun s : K => 𝒮.darts s) m := by
    have closes := (closes_of_mem_configurations hK).closesInside
    obtain ⟨w, passes, unique⟩ := named K (↑) closes (small K closes)
    let m (s : K) : Unit × ShortList _ :=
      ((), ⟨(𝒮.darts s).map (label w), by simp [darts, lettersAt_ne_nil, deg]⟩)
    refine ⟨m, ⟨⟨w, fun _ => rfl⟩, fun s => (valid_iff rfl).2 (passes s)⟩, ?_⟩
    rintro m' ⟨⟨w', eq⟩, valid⟩
    have same := unique w' fun s => (valid_iff (eq s)).1 (valid s)
    refine funext fun s => Prod.ext rfl (Subtype.ext ((eq s).trans (List.map_congr_left ?_)))
    rintro ⟨i | a, b⟩ mem
    · rfl
    · exact Prod.ext rfl (same s a b (List.mem_rotate.2 mem))
  obtain ⟨lift, bij, lifts⟩ := discs.formsMaps.exists_bijOn_labelled x (le_refl ⊤)
    (by simpa only [Pi.top_apply, Prop.top_eq_true, and_true] using! labels)
  refine .symm (sum_nbij lift (fun _ hK => (bij.mapsTo hK).1) bij.injOn
    (fun _ hJ => bij.surjOn ⟨hJ, trivial⟩) fun K hK => ?_)
  rw [prod_eq_multiset_prod, ← (lifts K hK).1, Multiset.map_map]
  rfl

section
open VertexModel

variable (ht : 8 ≤ t) (hD : card D ≤ 2 ^ (3 * t ^ 4))
include ht hD

theorem card_labelled_le {𝒮 : VertexModel (Fin (e + 1) ⊕ A) D} (legs : e + 1 ≤ 2 ^ t)
    (hA : card A ≤ 2 ^ (128 * t ^ 4)) (h𝒮 : card 𝒮.Site ≤ 2 ^ (128 * t ^ 4))
    (Valid : Unit × ShortList (_ × EdgeCertificate (2 ^ (3 * t))) → Prop) :
    let L := EdgeCertificate (2 ^ (3 * t))
    e + 1 + card L ≤ 2 ^ (16 * t) ∧ card (Option A × D × L) ≤ 2 ^ (16 * t) ^ 4 ∧
      card (𝒮.LabelledSite Valid) ≤ 2 ^ ((16 * t) ^ 4 / 32) := by
  intro L
  have short : t ≤ t ^ 4 := Nat.le_self_pow four_ne_zero t
  have names : card L ≤ 2 ^ (12 * t + 4) := card_edgeCertificate.trans_le (by log_bound)
  have data : card (D × L) ≤ 2 ^ (17 * t ^ 4) := by
    rw [Fintype.card_prod]
    log_bound
  refine ⟨by log_bound, ?data, ?sites⟩
  case data =>
    grw [Fintype.card_prod, Fintype.card_option, hA]
    log_bound
  have letters : card (Dart (Fin (e + 1) ⊕ A) × D × L) ≤ 2 ^ (256 * t ^ 4) := by
    grw [Fintype.card_prod, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
      hA, Fintype.card_bool]
    log_bound
  calc _ ≤ card (𝒮.Site × ShortList (Dart (Fin (e + 1) ⊕ A) × D × L)) :=
        Fintype.card_le_of_injective
          (fun u => (u.site, u.letters)) fun _ => by grind [LabelledSite.ext]
    _ ≤ 2 ^ (128 * t ^ 4) * (2 ^ (256 * t ^ 4) + 1) ^ 4 := by
      grw [Fintype.card_prod, ShortList.card_le, letters, h𝒮]
    _ ≤ _ := by log_bound

theorem FormsDiscs.exists_discModel_of_card_le {𝒮 : VertexModel (Fin (e + 1) ⊕ A) D}
    (discs : FormsDiscs 𝒮.darts)
    (few : ∀ K : Finset 𝒮.Site, ClosesInside (fun s : K => 𝒮.darts s) →
      ∑ s : K, (𝒮.darts s).length + e + 1 < 2 ^ (3 * t))
    (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4) (legs : e + 1 ≤ 2 ^ t)
    (names : card A ≤ 2 ^ (128 * t ^ 4)) (sites : card 𝒮.Site ≤ 2 ^ (128 * t ^ 4))
    {entry : 𝒮.Site → Weight c} (small : ∀ s, entry s ∈ smallTerms (2 ^ (16 * t)))
    (bit : Bool ↪ D) : ∃ 𝒟 : DiscModel e (16 * t) c, ∀ x,
      𝒟.value x = 𝒮.partitionFunction entry (legLetters (bit ∘ x)) := by
  classical
  have := Nonempty.intro (bit true)
  let L := EdgeCertificate (2 ^ (3 * t))
  obtain ⟨Valid, certified, value_eq⟩ := discs.exists_certified few deg entry
  let 𝒯 := 𝒮.labelled Valid
  obtain ⟨card_edge, card_datum, card_site⟩ := card_labelled_le ht hD legs names sites Valid
  obtain ⟨write, bit_eq⟩ : ∃ write : Option A × D × L ↪ Bits ((16 * t) ^ 4 + 1),
      ∀ b, write (none, bit b, Classical.arbitrary L) = constantString b := by
    obtain ⟨f⟩ : Nonempty (Option A × D × L ↪ Bits ((16 * t) ^ 4 + 1)) :=
      Function.Embedding.nonempty_of_card_le (card_datum.trans (by simp [pow_succ]))
    obtain ⟨σ, hσ⟩ :=
      Equiv.Perm.exists_extending_pair (fun b => f (none, bit b, Classical.arbitrary L)) _
      (fun _ => by simp) constantString.injective
    exact ⟨f.trans σ.toEmbedding, hσ⟩
  let f := fun ((d, a) : Dart (Fin (e + 1) ⊕ A) × D × L) =>
    (labelAsName (d, a.2), write (d.1.getRight?, a))
  have injective : f.Injective := by
    rintro ⟨⟨_ | _, _⟩, _⟩ ⟨⟨_ | _, _⟩, _⟩ <;> simp +contextual [f, labelAsName]
  choose p σ bounded counted entry_eq using small
  let 𝒰 : VertexModel _ _ :=
    { Site := {s : 𝒯.Site // p s.site}
      lettersAt s := (𝒯.lettersAt s).map f
      lettersAt_ne_nil := by simp [lettersAt_ne_nil] }
  have darts_eq (s) : 𝒰.darts s = s.1.vertex.2.val.map labelAsName := by
    simp only [darts, 𝒰, LabelledSite.vertex, ShortList.map, List.map_map]
    rfl
  let 𝒟 : DiscModel e (16 * t) c :=
    { Name := _, vertexModel := 𝒰, card_edge
      card_site := (Fintype.card_subtype_le _).trans card_site
      formsDiscs := certified.comp Subtype.val darts_eq
      length_le s := by simpa [𝒰, 𝒯] using s.1.letters.2.2
      exponent s := σ s.1.site
      abs_le s := bounded _
      one_le s := counted _ }
  refine ⟨𝒟, fun x => ?_⟩
  let o : Multiset (Dart (_ ⊕ A) × D × L) := labelledLegs (bit ∘ x)
  have written : o.map f = legLetters (constantString ∘ x) := by
    simp [o, f, dartLabelMultiset, bit_eq, labelAsName, Function.comp_def]
  calc 𝒟.value x = 𝒰.partitionFunction 𝒟.table (o.map f) := by rw [written]
    _ = 𝒯.partitionFunction (entry ·.site) o :=
        partitionFunction_map injective (fun _ => rfl) Subtype.val_injective
          (letters := fun _ => rfl)
          (entries := fun s => by simpa [s.2] using entry_eq s.1.site)
          (zero := by simp +contextual [𝒰, ← entry_eq])
    _ = 𝒮.partitionFunction entry (legLetters (bit ∘ x)) := value_eq _

theorem FormsDiscs.exists_discModel {H : Type} [Fintype H] {shape : H → List _} {ne}
    (discs : FormsDiscs shape) {T : H → Type} [∀ h, Fintype (T h)] {F : Sigma T → _}
    (draws : ∀ ν, IsPlanarContraction (smallTerms (2 ^ (16 * t))) M (shape ν.1).length (F ν))
    (hM : M ≤ 2 ^ t) (edges : e + 1 + card A ≤ 2 ^ t) (terms : card (Sigma T) ≤ 2 ^ (105 * t ^ 4))
    (bit : Bool ↪ D) :
    ∃ 𝒟 : DiscModel e (16 * t) c, ∀ x, 𝒟.value x = (ofShapes D shape ne).partitionFunction
      (fun r => ∑ ν, F ⟨r.1, ν⟩ (.ofFn r.2)) (legLetters (A := A) (bit ∘ x)) := by
  classical
  have := Nonempty.intro (bit true)
  choose Γ table mem value using draws
  have copies : FormsDiscs fun ν : Sigma T => shape ν.1 := discs.comp _ fun _ => rfl
  let 𝒮 := ofShapes D (PlaneNet.substitute Γ) (copies.substitute Γ).rooted.ne_nil
  let entry (s : 𝒮.Site) := table s.1.1 s.1.2 (.ofFn s.2)
  have plane : FormsDiscs 𝒮.darts := (copies.substitute Γ).comp _ darts_ofShapes
  have legs : e + 1 ≤ 2 ^ t := le_of_add_le_left edges
  have hcardLeTwoPow : card A ≤ 2 ^ t := le_of_add_le_right edges
  have short : t ≤ t ^ 4 := Nat.le_self_pow four_ne_zero t
  have old : card (Dart (Fin (e + 1) ⊕ A)) ≤ 2 ^ (t + 1) := by simpa [pow_succ]
  have few (K : Finset 𝒮.Site) (closes : ClosesInside fun s : K => 𝒮.darts s) :
      ∑ s : K, (𝒮.darts s).length + e + 1 < 2 ^ (3 * t) := by
    simp only [𝒮, darts_ofShapes] at closes ⊢
    calc _ ≤ 4 * M * card (Dart (Fin (e + 1) ⊕ A)) + (e + 1) := by
          grw [copies.sum_length_substitute_le Γ (u := fun s : K => s.val.fst) closes, add_assoc]
      _ < 2 ^ (3 * t) := by log_bound
  have names := calc card (A ⊕ Σ ν, (Γ ν).Edge)
    _ = card A + ∑ ν, card (Γ ν).Edge := by rw [Fintype.card_sum, Fintype.card_sigma]
    _ ≤ card A + card (Sigma T) * (2 * M) := by
        grw [PlaneGraph.card_edge_le, sum_const, card_univ, smul_eq_mul]
    _ ≤ 2 ^ (128 * t ^ 4) := by log_bound
  have vertices : card (Σ ν, (Γ ν).Vertex) ≤ card (Sigma T) * M := by
    grw [Fintype.card_sigma, PlaneGraph.card_le, sum_const, card_univ, smul_eq_mul]
  have sites := calc card 𝒮.Site
    _ = ∑ v : Σ ν, (Γ ν).Vertex, card D ^ ((Γ v.1).darts v.2).length := by
        refine (Fintype.card_sigma ..).trans ?_
        simp only [Fintype.card_pi_const, List.length_map]
    _ ≤ card (Sigma T) * M * card D ^ 4 := by
        grw [PlaneGraph.length_le, sum_const, card_univ, smul_eq_mul, vertices]
    _ ≤ 2 ^ (128 * t ^ 4) := by log_bound
  have deg (s) : (𝒮.lettersAt s).length ≤ 4 := by simp [𝒮, PlaneGraph.length_le]
  obtain ⟨𝒟, value_eq⟩ : ∃ 𝒟 : DiscModel e (16 * t) c, ∀ x,
      𝒟.value x = 𝒮.partitionFunction entry (legLetters (bit ∘ x)) :=
    plane.exists_discModel_of_card_le ht hD few deg legs names sites (fun _ => mem ..) bit
  exact ⟨𝒟, fun x => (value_eq x).trans (discs.partitionFunction_substitute value _)⟩

end

open Classical in
theorem IsPlanarCount.isPlanarContraction_term {g : List D → ℤ} {v : ℕ} {τ : Exponent c}
    (h : IsPlanarCount v ℓ g) (counted : v ≤ τ 1) (bounded : ∀ i, |τ i| ≤ Y) :
    IsPlanarContraction (smallTerms Y) v ℓ fun l => g l • term τ := by
  obtain ⟨Γ, T, mem, value⟩ := h
  obtain ⟨u₀⟩ := Γ.nonempty
  let N := card Γ.Vertex
  let σ (u) : Exponent c := Pi.single 1 1 + if u = u₀ then τ - Pi.single 1 ↑N else 0
  have total : ∑ u, σ u = τ := by simp [σ, N, sum_add_distrib, ← Pi.single_smul', -nsmul_eq_mul]
  have small (u) : (∀ i, |σ u i| ≤ Y) ∧ 1 ≤ σ u 1 := by
    have vertices : N ∈ Set.Icc 1 v := ⟨Fintype.card_pos, Γ.card_le⟩
    simp only [σ, Pi.add_apply, ite_apply, Pi.sub_apply, Pi.zero_apply]
    grind [bounded 1]
  refine ⟨Γ, fun u l => T u l • term (σ u), fun u l => ?entries, fun x => ?value⟩
  case entries => exact (mem u l).imp fun _ eq => ⟨σ u, (small u).1, (small u).2, by rw [eq]⟩
  case value => simp [value, PlaneGraph.value, prod_smul, prod_term, total, sum_smul, -zsmul_eq_mul]

variable (n β M Y) in
def RewritesToPlanarContractions (F : (Fin ℓ → D) → Weight (c + 1)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (part : J → List D → Weight (c + 4)), card J ≤ 2 ^ n ∧
    (∀ ν, IsPlanarContraction (smallTerms Y) M ℓ (part ν)) ∧
      ∀ δ, Rewrites β M (F δ) (∑ ν, part ν (.ofFn δ))

theorem RewritesToPlanarContractions.sum {K : Type} [Fintype K]
    {F : K → (Fin ℓ → D) → Weight (c + 1)}
    (h : ∀ κ, RewritesToPlanarContractions n Y M β (F κ)) (hK : card K ≤ 2 ^ m) :
    RewritesToPlanarContractions (m + n) Y M β (∑ κ, F κ ·) := by
  choose J _ part (card_le : ∀ κ, card (J κ) ≤ 2 ^ n) drawn rewrites using h
  refine ⟨Sigma J, inferInstance, _, ?_, fun ν => drawn ν.1 ν.2, fun δ => ?_⟩
  · grw [Fintype.card_sigma, card_le, sum_const, card_univ, smul_eq_mul, hK, pow_add]
  · simpa only [Fintype.sum_sigma] using .sum (rewrites · δ)

variable (β M Y) in
theorem IsPlanarCount.exists_isPlanarContraction_mem_fewVertices {g : List D → ℤ} {i : ℕ}
    (h : IsPlanarCount i ℓ g) {τ : Exponent c} (hτ : ∀ j, |τ j| ≤ X) (b e η : ℕ)
    (cost : e + 2 * β * i ≤ b + 2 * M * η + 3 * β * ℓ) (bounded : X + b + e + i + η + ℓ ≤ Y) :
    ∃ T : List D → Weight (c + 4), IsPlanarContraction (smallTerms Y) i ℓ T ∧
      ∀ l, T l ∈ fewVertices β M ∧
      forget (forget (T l)) = ((-2) ^ e * g l) • dyadic (τ 0 + b) (vecCons η (vecCons ℓ τ)) := by
  let σ : Exponent (c + 4) := vecCons (τ 0 + b - e) (vecCons i (vecCons η (vecCons ℓ τ)))
  have small : ∀ j, |σ j| ≤ Y := by
    simp only [σ, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    grind [hτ 0]
  have sparse : term σ ∈ fewVertices β M :=
    have le : 2 * β * i ≤ τ 0 + b - e - τ 0 + 2 * M * η + 3 * β * ℓ := by grind
    fun _ mem => mem_singleton.1 (Finsupp.support_single_subset mem) ▸ le
  refine ⟨_, h.isPlanarContraction_term (τ := σ) le_rfl small, fun l => ⟨zsmul_mem sparse _, ?_⟩⟩
  simp [σ, neg_two_pow_mul_smul_dyadic, -zsmul_eq_mul]

theorem IsSumOfPlanarCounts.rewritesToPlanarContractions {f : List D → ℤ} {b : ℕ}
    (h : IsSumOfPlanarCounts (b := β + b) n M ℓ (((-2) ^ b : ℤ) * f ·)) (grid : IsPlanarCount M ℓ f)
    (hb : b = 2 * β * M) (hℓ : ℓ ∈ Set.Icc 1 M) {τ : Exponent c}
    (hτ : ∀ i, |τ i| ≤ X) (hY : X + 8 * β * M ≤ Y) (β_pos : 0 < β) :
    RewritesToPlanarContractions (n + 3) Y M β fun δ : Fin ℓ → D =>
      f (.ofFn δ) • dyadic (τ 0) (vecCons ℓ τ) := by
  obtain ⟨J, _, e, i, g, card_le, fills, sum_eq⟩ := h
  let u (δ : Fin ℓ → D) := ∑ ν, (-2) ^ e ν * g ν (.ofFn δ)
  let w (δ) := (-2) ^ b * f (.ofFn δ) - u δ
  have congruent (δ) : (-2) ^ (β + b) ∣ w δ := by
    have eq : (u δ : ZMod (2 ^ (β + b))) = ((-2) ^ b * f (.ofFn δ) : ℤ) := by
      simpa [u] using (sum_eq _ List.length_ofFn).symm
    exact Int.natAbs_dvd.1 (by simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 eq)
  obtain ⟨ℓ_pos, ℓ_le⟩ := hℓ
  have le_ports : β ≤ β * ℓ := Nat.le_mul_of_pos_right β ℓ_pos
  have ports_le : β * ℓ ≤ β * M := by gcongr
  have M_le : M ≤ β * M := Nat.le_mul_of_pos_left M β_pos
  have cost (ν) : i ν ≤ M ∧ e ν + 1 + 2 * β * i ν ≤ b + 3 * β * ℓ := by
    obtain ⟨tree, low⟩ | ⟨error, low⟩ := (fills ν).1
    · rw [tree]
      lia
    · rw [error]
      lia
  obtain ⟨F, drawn_F, hF⟩ :=
    grid.exists_isPlanarContraction_mem_fewVertices Y M β hτ b (e := b) (η := β)
    (cost := by lia) (bounded := by lia)
  choose! T drawn_T hT using fun ν (k η) (hk : k ≤ 1) (hη : η ≤ β) =>
    (fills ν).2.exists_isPlanarContraction_mem_fewVertices Y M β hτ b (e := e ν + k) η
      (cost := by grind [cost ν]) (bounded := by grind [cost ν])
  have expand (δ) :
      w δ = (-2) ^ b * f (.ofFn δ) + u δ + ∑ ν, (-2) ^ (e ν + 1) * g ν (.ofFn δ) := by
    simp only [w, u, pow_succ', mul_assoc, ← mul_sum]
    ring
  let part : Option (J ⊕ J ⊕ J) → List D → Weight (c + 4) :=
    Option.elim' F (Sum.elim (T · 0 0) (Sum.elim (T · 0 β) (T · 1 β)))
  have total (δ) : forget (forget (∑ ν, part ν (.ofFn δ))) =
      u δ • dyadic (τ 0 + b) (vecCons 0 (vecCons ℓ τ)) +
        w δ • dyadic (τ 0 + b) (vecCons β (vecCons ℓ τ)) := by
    simp [expand, part, hF, hT, u, add_smul, sum_smul, -zsmul_eq_mul]
    abel
  have few : card (Option (J ⊕ J ⊕ J)) ≤ 2 ^ (n + 3) := by
    grind [Fintype.card_option, Fintype.card_sum, n.one_le_two_pow]
  have drawn : ∀ ν, IsPlanarContraction (smallTerms Y) M ℓ (part ν) := by
    rintro (_ | ν | ν | ν)
    · exact drawn_F
    all_goals exact (drawn_T ν _ _ (by omega) (by omega)).mono (cost ν).1
  refine ⟨_, _, part, few, drawn, fun δ =>
    ⟨?_, ?_, sum_mem (by simp [part, Option.forall, hF, hT])⟩⟩
  ·
    rw [total]
    simp [← add_smul, w, neg_two_pow_mul_smul_dyadic, -zsmul_eq_mul]
  ·
    obtain ⟨a, ha⟩ := congruent δ
    have integer : u δ = (-2) ^ b * (f (.ofFn δ) - (-2) ^ β * a) := by grind
    rw [total, ha, integer, neg_two_pow_mul_smul_dyadic, neg_two_pow_mul_smul_dyadic]
    refine add_mem ?_ ?_ <;> exact AddSubmonoid.subset_closure ⟨_, _, _, rfl, by simp⟩

variable {g : ℕ}

local notation "B" => massBound g

namespace VertexModel

variable {𝒮 : VertexModel (Fin (e + 1) ⊕ A) D} [LinearOrder (Dart (Fin (e + 1) ⊕ A))]

theorem Patch.card_le (P : 𝒮.Patch g) : #P.1 ≤ B := by grind [P.2.card_le, card_def]

theorem Patch.length_le (P : 𝒮.Patch g) : (orderedPorts P.1).length ≤ B := by
  grw [P.2.length_le, ← P.2.card_le]
  simpa [mul_comm] using! sum_le_sum fun (v : P.1) (_ : v ∈ univ) => v.1.2.length_le

open Classical in
theorem card_endLabels_and_patch_le (edges : e + 1 + card A ≤ 2 ^ t)
    (room : 32 * (B + 1) * ((192 * g + 1) * (t + 2)) ≤ n) :
    card (EndLabels (Fin (e + 1)) A g) ≤ 2 ^ n ∧ card (𝒮.Patch g) ≤ 2 ^ n := by
  let Λ := Fin (e + 1)
  set u := (192 * g + 1) * (t + 2)
  have darts : card (Dart (Λ ⊕ A)) ≤ 2 ^ (t + 2) := by
    simp [Λ]
    log_bound
  have labels : card (VertexLabel Λ A g) ≤ 2 ^ u := by
    rw [Fintype.card_fun, Fintype.card_fin]
    log_bound
  have ends : card (EndLabels Λ A g) ≤ 2 ^ (2 * u) := by
    rw [Fintype.card_fun, Fintype.card_bool]
    log_bound
  have long : t + 2 ≤ u := by lia
  have members : card (Option (LabelledVertex Λ A g)) ≤ 2 ^ (32 * u) := by
    grw [Fintype.card_option, Fintype.card_prod, ShortList.card_le, Fintype.card_prod (Dart _)]
    log_bound
  have short (P : 𝒮.Patch g) : P.1.toList.length ≤ B := by simpa using P.card_le
  refine ⟨by log_bound, ?_⟩
  calc _ ≤ card (Fin B → Option (LabelledVertex Λ A g)) :=
        Fintype.card_le_of_injective (places B ·.1.toList) fun P P' same => Subtype.ext <| by
          rw [← val_inj, ← coe_toList, eq_of_places_eq (short P) (short P') same, coe_toList]
    _ ≤ _ := by
        rw [Fintype.card_pi_const]
        log_bound

end VertexModel

open PlaneNet.VertexModel

variable (𝒟 : DiscModel e t c)

noncomputable instance : LinearOrder (Dart (Fin (e + 1) ⊕ 𝒟.Name)) :=
  WellOrderingRel.isWellOrder.linearOrder

open Classical in
noncomputable def DiscModel.patchEntry : (patchModel g 𝒟.formsDiscs).Site → Weight (c + 1)
  | ⟨P, δ⟩ => (∑ s : PatchConfiguration P δ, ∏ v, extend (𝒟.table (s.1 v).1.site)) *
      firstVariable ^ (orderedPorts P.1).length

variable (g) in
noncomputable abbrev DiscModel.patchValue (x : Bits (e + 1)) : Weight (c + 1) :=
  (patchModel g 𝒟.formsDiscs).partitionFunction 𝒟.patchEntry
    (labelledLegs (constantString ∘ x))

open Classical in
theorem DiscModel.exists_patchEntry_eq_sum_dyadic (P : 𝒟.vertexModel.Patch g) :
    let ℓ := (orderedPorts P.1).length
    ∃ (K : Type) (_ : Fintype K) (σ : K → Exponent c) (f : K → List _ → ℤ),
      card K ≤ 2 ^ ((t + 2) * (c + 1) * B) ∧ (∀ κ i, |σ κ i| ≤ (B * 2 ^ t : ℕ)) ∧
      (∀ κ, IsSmallNetwork (2 * B) (t ^ 4) ℓ (f κ)) ∧
      ∀ δ, 𝒟.patchEntry ⟨P, δ⟩ =
        ∑ κ, f κ (.ofFn δ) • dyadic (σ κ 0) (vecCons ℓ (σ κ)) := by
  intro ℓ
  let 𝒯 := 𝒟.vertexModel.clusterLabelled g
  let Sites (v : P.1) := {u : 𝒯.Site // u.vertex = v}
  let Fits (δ) := 𝒯.HasEdgeData (orderedPorts P.1).get δ
  have few (v) : card (Sites v) ≤ card 𝒟.vertexModel.Site :=
    Fintype.card_le_of_injective (·.1.site) fun u u' same =>
      Subtype.ext (LabelledSite.eq_of_vertex_eq same (u.2.trans u'.2.symm))
  have parties : ℓ + Fintype.card P.1 ≤ 2 * B := by
    unfold ℓ
    grw [Fintype.card_coe, P.card_le, P.length_le, two_mul]
  let : DecidableEq P.1 := Classical.decEq _
  let K := P.1 → exponentBox c (2 ^ t)
  let exponent (v) (u : Sites v) : exponentBox c (2 ^ t) :=
    ⟨_, mem_exponentBox.2 (𝒟.abs_le u.1.site)⟩
  let count (κ : K) (δ) : ℤ :=
    #{s : ∀ v, Sites v | Fits δ (univ.1.map (s · |>.1)) ∧ ∀ v, exponent v (s v) = κ v}
  have counted (κ : K) : ∃ f, IsSmallNetwork (2 * B) (t ^ 4) ℓ f ∧
      ∀ δ, f (.ofFn δ) = count κ δ := by
    convert (isCombinatorialMap_orderedPorts P).exists_isSmallNetwork
      (deg := by simp [ShortList.length_le]) parties (show 8 * (t ^ 4 / 32) ≤ t ^ 4 / 2 by omega)
      (choices := fun v => (few v).trans 𝒟.card_site) (fun _ => SiteChoice.darts_eq)
      fun v u => exponent v u = κ v
  choose f network numerator using counted
  let σ (κ : K) : Exponent c := ∑ v, (κ v).1
  have sorted (δ) : ∑ s : PatchConfiguration P δ, ∏ v, 𝒟.table (s.1 v).1.site =
      ∑ κ, count κ δ • term (σ κ) :=
    calc _ = ∑ s : ∀ v, Sites v with Fits δ (univ.1.map (s · |>.1)),
            ∏ v, 𝒟.table (s v).1.site := .symm (sum_subtype _ mem_filter_univ _)
      _ = ∑ s : ∀ v, Sites v with Fits δ (univ.1.map (s · |>.1)),
            term (σ fun v => exponent v (s v)) := by simp only [prod_term, σ, exponent]
      _ = _ := by
          rw [← sum_fiberwise' _ (fun (s : ∀ v, Sites v) v => exponent v (s v)) fun κ => term (σ κ)]
          simp [count, filter_filter, funext_iff, K, -Subtype.forall]
  have choices : card K ≤ 2 ^ ((t + 2) * (c + 1) * B) := by
    grw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
      card_exponentBox_le (Nat.pow_lt_pow_succ one_lt_two), ← pow_mul, P.card_le]
  have σ_le (κ i) : |σ κ i| ≤ (B * 2 ^ t : ℕ) := by
    simp only [σ, Finset.sum_apply]
    grw [abs_sum_le_sum_abs, mem_exponentBox.1 (κ _).2, sum_const, card_univ,
      Fintype.card_coe, P.card_le]
    simp
  refine ⟨K, inferInstance, σ, f, choices, σ_le, network, fun δ => ?_⟩
  simp only [patchEntry, ← map_prod, ← map_sum, sorted]
  simp only [map_sum, map_zsmul, sum_mul, smul_mul_assoc,
    extend_dyadic_mul_firstVariable_pow, numerator, ℓ]

open Classical in
theorem DiscModel.exists_rewrites_of_patches {c' : ℕ}
    (few : card (𝒟.vertexModel.Patch g) ≤ 2 ^ t ^ 4)
    (data : card (Bits (t ^ 4 + 1) × EndLabels (Fin (e + 1)) 𝒟.Name g) ≤ 2 ^ (3 * t ^ 4))
    {F : (patchModel g 𝒟.formsDiscs).Site → Weight (c' + 1)}
    (entries : ∀ P, RewritesToPlanarContractions (t ^ 4 + (100 * t ^ 4 + 3))
      (2 ^ (16 * t)) M β (F ⟨P, ·⟩))
    (ht : 8 ≤ t) (hM : M ≤ 2 ^ t) : ∃ 𝒟' : DiscModel e (16 * t) (c' + 4), ∀ x,
      Rewrites β M (partitionFunction _ F (labelledLegs (constantString ∘ x))) (𝒟'.value x) := by
  set D := Bits (t ^ 4 + 1) × EndLabels (Fin (e + 1)) 𝒟.Name g
  choose J _ part (card_le : ∀ P, card (J P) ≤ 2 ^ (t ^ 4 + (100 * t ^ 4 + 3))) drawn rewrites
    using entries
  let Z (x) := (patchModel g 𝒟.formsDiscs).partitionFunction
    (fun r => ∑ ν, part r.1 ν (.ofFn r.2)) (legLetters x)
  have terms : card (Sigma J) ≤ 2 ^ (105 * t ^ 4) := by
    have wide : 1 ≤ t ^ 4 := Nat.one_le_pow _ _ (by omega)
    grw [Fintype.card_sigma, card_le, sum_const, card_univ, smul_eq_mul, few]
    log_bound
  let bit : Bool ↪ D := constantString.trans (.sectL _ (Classical.arbitrary _))
  obtain ⟨𝒟', value_eq : ∀ x, 𝒟'.value x = Z (bit ∘ x)⟩ :=
    (formsDiscs_orderedPorts 𝒟.formsDiscs).exists_discModel ht data
      (fun ν : Sigma J => drawn ν.1 ν.2) hM 𝒟.card_edge terms bit
  refine ⟨𝒟', fun x => ?_⟩
  rw [value_eq]
  exact .sum fun _ => .prod fun r => rewrites r.1 r.2

variable (g) in
theorem DiscModel.eventually_exists_rewrite {O : Type} [Tensor.NormedDomain O]
    (h : ¬Tensor.HasNonTreeFunctional O) : ∃ M ≥ 2, ∀ᶠ t in Filter.atTop,
      ∀ {c e : ℕ} (𝒟 : DiscModel e t c), c ≤ t → ∃ 𝒟' : DiscModel e (16 * t) (c + 4),
        ∀ x, Rewrites (M * (2 ^ g * t ^ 4)) M (𝒟.patchValue g x) (𝒟'.value x) := by
  classical
  set G := 2 ^ g
  have hG : 0 < G := g.two_pow_pos
  obtain ⟨M, vertices, le_M, patches⟩ : ∃ M, B + (2 * (2 * B) + 1) ^ 2 ≤ M ∧ 2 ≤ M ∧
      32 * (B + 1) * (192 * g + 1) ≤ M :=
    ⟨_, le_add_right le_self_add, le_add_right le_add_self, le_add_self⟩
  refine ⟨M, le_M, ?_⟩
  filter_upwards [(Filter.tendsto_pow_atTop four_ne_zero).eventually
    (eventually_isSumOfPlanarCounts h (2 * B) (3 * (M * (M * G))) (le_of_add_le_right vertices)),
    Filter.eventually_ge_atTop (4 * M + G)] with t splits large c e 𝒟 hc
  let n := t ^ 4
  have bits := calc M * (t + 2) * (t + 2)
    _ ≤ M * (2 * t) * (2 * t) := by gcongr <;> omega
    _ = 4 * M * 1 * t ^ 2 := by ring
    _ ≤ t * t * t ^ 2 := by gcongr <;> omega
    _ = n := by ring
  have labels : 32 * (B + 1) * ((192 * g + 1) * (t + 2)) ≤ n := by
    grw [← mul_assoc, patches, ← bits]; lia
  obtain ⟨ends, few⟩ : card (EndLabels _ 𝒟.Name g) ≤ 2 ^ n ∧
      card (𝒟.vertexModel.Patch g) ≤ 2 ^ n :=
    card_endLabels_and_patch_le 𝒟.card_edge labels
  let D := Bits (n + 1) × EndLabels (Fin (e + 1)) 𝒟.Name g
  let : Inhabited D := Classical.inhabited_of_nonempty inferInstance
  have wide : 2 ^ n ≤ card D :=
    .trans (by simp [pow_succ]) (Fintype.card_le_of_surjective _ Prod.fst_surjective)
  have data : card D ≤ 2 ^ (3 * n) := by
    grw [Fintype.card_prod, ends, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    log_bound
  set β := M * (G * n) with hβ
  have le_β : M ≤ β := Nat.le_mul_of_pos_right M (Nat.mul_pos hG (Nat.pow_pos (by omega)))
  have β_le : β ≤ β * M := Nat.le_mul_of_pos_right β (by omega)
  have exponents : B * 2 ^ t + 8 * (M * (G * t ^ 4)) * M ≤ 2 ^ (16 * t) := by log_bound
  refine 𝒟.exists_rewrites_of_patches few data (entries := fun P => ?_) (by omega) (by log_bound)
  let ℓ := (orderedPorts P.1).length
  have ports : ℓ ∈ Set.Icc 1 M :=
    ⟨List.length_pos_iff.2 ((formsDiscs_orderedPorts 𝒟.formsDiscs).rooted.ne_nil P),
      by grind [P.length_le]⟩
  obtain ⟨K, _, σ, f, choices, bounded, networks : ∀ κ, IsSmallNetwork (2 * B) n ℓ (f κ),
    entry_eq⟩ := 𝒟.exists_patchEntry_eq_sum_dyadic P
  have monomials := calc card K
    _ ≤ 2 ^ ((t + 2) * (c + 1) * B) := choices
    _ ≤ 2 ^ n := by grw [← bits, show B ≤ M by omega, show c + 1 ≤ t + 2 by omega, mul_rotate M]
  rw [funext entry_eq]
  refine .sum (hK := monomials) fun κ => ?_
  have grid : IsPlanarCount M ℓ (f κ) := ((networks κ).isPlanarCount wide ports.1).mono (by omega)
  have precision : β + 2 * β * M ≤ 3 * (M * (M * G)) * n := by lia
  have split (μ : ℤ) : IsSumOfPlanarCounts (b := β + 2 * β * M) (100 * n) M ℓ (μ * f κ ·) :=
    splits D ⟨wide, data⟩ ℓ ports.1 (f κ) (networks κ) _ precision μ
  exact (split _).rewritesToPlanarContractions grid (hb := rfl) ports
    (bounded κ) exponents (by omega)

end PlaneNet
