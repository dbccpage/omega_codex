import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Spreading.TightSets
later_mathlib

open Finset Tensor Real TopologicalSpace
open Fintype (card)
open Function (update)

noncomputable section

namespace Gaussian.PointedSpread

open Layout Message Classical

variable {O : Type} [NormedDomain O] {F : GeodesicFunctional O} {𝒩 : PointedSpread F}

variable (𝒩) in
structure HashedMessage : Type 1 extends 𝒩.Message where
  {Key : Type}
  {Hash : Type}
  [fintypeKey : Fintype Key]
  [fintypeHash : Fintype Hash]
  [nonemptyKey : Nonempty Key]
  [nonemptyHash : Nonempty Hash]
  hash : Key → Value → Hash

attribute [instance] HashedMessage.fintypeKey HashedMessage.fintypeHash HashedMessage.nonemptyKey
  HashedMessage.nonemptyHash

namespace HashedMessage

variable (σ : 𝒩.HashedMessage) (a : 𝒩.Message) (R B : NonemptyCompacts Plane)

abbrev layout (g : σ.Value → σ.Value := id) : Layout (σ.Ω × σ.Key) :=
  ((σ.told R).comap Prod.fst).refineByFibres (fun (ω, κ) => (κ, σ.hash κ (g (σ.value ω)))) B

abbrev size (g : σ.Value → σ.Value := id) : ℝ := (σ.layout R B g).size F (σ.weight ·.1)

def bound : ℝ := σ.P + (F.ghzRateOn R - 𝒩.𝒱.massCoeff) * σ.logCard +
  F.ghzRateOn B * log (card σ.Key) + (F.ghzRateOn (R ⊔ B) - F.ghzRateOn R) * log (card σ.Hash)

def Gains (x : ℝ) : Prop := exp (σ.bound R B + x) ≤ σ.size R B

def logCardSubLogCardHash : ℝ := σ.logCard - log (card σ.Hash)

abbrev pad (U : Type) [Fintype U] [Nonempty U] : 𝒩.HashedMessage where
  toMessage := (label 𝒩 U).prod σ.toMessage
  Key := σ.Key
  Hash := U × σ.Hash
  hash κ := .map id (σ.hash κ)

variable {σ a} (e : a.Value → Equiv.Perm σ.Value)

abbrev shuffle : 𝒩.HashedMessage where
  toMessage := (a.prod σ.toMessage).map fun (α, c) => e α c
  Key := a.Value × σ.Key
  Hash := σ.Hash
  hash := fun (i, κ) => σ.hash κ ∘ (e i).symm

def guessWeight (E : a.Value → a.Value → Prop) : (shuffle e).Ω × (shuffle e).Key → O :=
  fun (z, i, _) => if E i (a.value z.1) then (shuffle e).weight z else 0

variable {R B e} {x : ℝ}

theorem Gains.le (gains : σ.Gains R B x) (tight : 𝒩.IsTight (R ⊔ B)) :
    x ≤ (F.ghzRateOn (R ⊔ B) - F.ghzRateOn R) * σ.logCardSubLogCardHash := by
  let N := (σ.told (R ⊔ B)).prod (constOn B (⊥ : Setoid σ.Key))
  have finer (p) : N.partitionAt p ≤ (σ.layout R B).partitionAt p := by
    rintro ⟨ω, κ⟩ ⟨ω', κ'⟩ ⟨⟨old, value : p ∈ R ⊔ B → σ.value ω = σ.value ω'⟩, key : p ∈ B → κ = κ'⟩
    exact ⟨⟨old, (value <| .inl ·)⟩, fun hp => by simp [Setoid.ker_def, key hp, value (.inr hp)]⟩
  have le := calc exp (σ.bound R B + x) ≤ N.size F (σ.weight ·.1) :=
        gains.trans (size_le_of_partitionAt F finer)
    _ ≤ exp (σ.P + (F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * σ.logCard +
          F.ghzRateOn B * log (card σ.Key)) := by
        grw [size_prod_constOn_le, tight σ.toMessage, ← exp_add]
  rw [exp_le_exp, bound] at le
  rw [logCardSubLogCardHash]
  linear_combination le

theorem Gains.pad (gains : σ.Gains R B x) (U : Type) [Fintype U] [Nonempty U] :
    (σ.pad U).Gains R B x :=
  calc exp ((σ.pad U).bound R B + x)
    _ = exp (F.ghzRateOn (R ⊔ B) * log (card U)) * exp (σ.bound R B + x) := by
        simp [bound, logCard, log_mul, ← exp_add]
        ring
    _ ≤ ((constOn (R ⊔ B) (⊥ : Setoid U)).prod (σ.layout R B)).size F (1 ⊠ (σ.weight ·.1)) := by
        grw [show _ ≤ _ from gains, ← size_constOn, ← size_prod]
        rfl
    _ ≤ (σ.pad U).size R B := by
        refine size_le_of_isSimulatedBy F
          (.of_equiv (Equiv.prodAssoc ..).symm (fun _ => rfl) fun p => ?_)
        intro (u, ω, κ) (u', ω', κ')
        simp [Setoid.ker_def, forall_and, or_imp, -Prod.forall]
        tauto

theorem size_guessWeight_le (i α) :
    ((shuffle e).layout R B).size F (guessWeight e (· = i ∧ · = α)) ≤
    exp a.P * σ.size R B ((e i).symm ∘ e α) := by
  let X := σ.layout R B ((e i).symm ∘ e α)
  let part (ω) := if a.value ω = α then a.weight ω else 0
  have address {ω c} (ne : part ω * c ≠ 0) : a.value ω = α :=
    (ite_ne_right_iff.1 (left_ne_zero_of_mul ne)).1
  obtain ⟨o, ho⟩ := 𝒩.copies.nonempty
  have cut_out : a.spread.size F part ≤ exp a.P :=
    (size_ite_le_of_le_ker F fun _ _ known => congrArg (· = α) (a.knows_value o ho known)).trans
      (𝒩.keeps _ a.on _ a.hasLogBound)
  calc _ = (a.spread.prod X).size F (part ⊠ (σ.weight ·.1)) := by
        refine size_eq_of_injective F (f := fun (ω₀, ω, κ) => ((ω₀, ω), i, κ)) (fun _ => by grind)
          ?support ?weight fun p z z' hz hz' => ?known
        case support =>
          rintro ⟨⟨ω₀, ω⟩, j, κ⟩ ne
          obtain rfl : j = i := by_contra fun other => ne (if_neg (other ·.1))
          exact ⟨(ω₀, ω, κ), rfl⟩
        case weight => simp [guessWeight, part]
        case known =>
          simp [X, Setoid.ker_def, address hz, address hz', forall_and, and_assoc, -Prod.forall]
    _ = a.spread.size F part * X.size F (σ.weight ·.1) := size_prod F _ X part (σ.weight ·.1)
    _ ≤ _ := mul_le_mul_of_nonneg_right cut_out (size_nonneg ..)

variable [F.IsHomogeneous]

theorem mul_le_size_guessWeight_eq : (a.told B).size F a.weight * σ.size R B ≤
    ((shuffle e).layout R B).size F (guessWeight e Eq) := by
  let moved : a.Value × σ.Ω × σ.Key → σ.Value := fun (α, ω, _) => e α (σ.value ω)
  let view : a.Value × σ.Ω × σ.Key → σ.Key × σ.Hash := fun (_, ω, κ) => (κ, σ.hash κ (σ.value ω))
  let Y := ((σ.spread.comap fun (_, ω, _) => ω).refineByFibres moved R).refineByFibres view B
  have slice (p α) (s t : σ.Ω × σ.Key) :
      Y.partitionAt p (α, s) (α, t) → (σ.layout R B).partitionAt p s t :=
    fun ⟨⟨old, value⟩, hashed⟩ => ⟨⟨old, fun hp => (e α).injective (value hp)⟩, hashed⟩
  let N : Layout (a.Ω × σ.Ω × σ.Key) :=
    ((a.told B).comap Prod.fst).commonRefinement (Y.comap (.map a.value id))
  let f : a.Ω × σ.Ω × σ.Key → (shuffle e).Ω × (shuffle e).Key :=
    fun (ω₀, ω, κ) => ((ω₀, ω), a.value ω₀, κ)
  have same (p) : ∀ z z',
      ((shuffle e).layout R B).partitionAt p (f z) (f z') ↔ N.partitionAt p z z' := by
    intro (ω₀, ω, κ) (ω₀', ω', κ')
    calc _ ↔ a.spread.partitionAt p ω₀ ω₀' ∧ σ.spread.partitionAt p ω ω' ∧
          (p ∈ R → e (a.value ω₀) (σ.value ω) = e (a.value ω₀') (σ.value ω')) ∧
          (p ∈ B → a.value ω₀ = a.value ω₀' ∧ κ = κ' ∧
            σ.hash κ (σ.value ω) = σ.hash κ' (σ.value ω')) := by
          simp [f, Setoid.ker_def, forall_and, and_assoc, -Prod.forall]
      _ ↔ _ := by
          simp [N, Y, moved, view, Setoid.ker_def, forall_and, -Prod.forall]
          tauto
  obtain ⟨o, ho⟩ := 𝒩.copies.nonempty
  calc (a.told B).size F a.weight * σ.size R B
    _ ≤ N.size F (a.weight ⊠ (σ.weight ·.1)) :=
        size_mul_size_le_twisted F (inf_le_left.trans (a.knows_value o ho)) slice ..
    _ = ((shuffle e).layout R B).size F (guessWeight e Eq) := by
        symm
        refine size_eq_of_injective F (f := f) (fun _ => by grind) ?support ?weight
          fun p z z' _ _ => same p z z'
        case support => simp +contextual [f, guessWeight]
        case weight => simp [f, guessWeight]

theorem gains_shuffle (gains : σ.Gains R B x) (inside : R ⊔ B ≤ 𝒩.region)
    (breaks : exp (a.P + F.ghzRateOn B * a.logCard + (F.ghzRateOn 𝒩.region * log 2 + 1)) <
      (a.told B).size F a.weight) (large : 2 * F.ghzRateOn 𝒩.region * a.logCard ≤ x)
    (small : ∀ i α, i ≠ α → σ.size R B ((e i).symm ∘ e α) ≤ exp (σ.bound R B)) :
    (shuffle e).Gains R B (x + 1) := by
  refine le_of_not_gt fun all => ?_
  set N := (shuffle e).layout R B
  set b := (shuffle e).bound R B
  have bound_eq : b = a.P + σ.bound R B + F.ghzRateOn B * a.logCard := by
    simp [b, bound, logCard, log_mul]
    ring
  have rate : F.ghzRateOn N.support ≤ F.ghzRateOn 𝒩.region :=
    F.ghzRateOn_mono (by simp [N, places_le, sup_le_iff.1 inside])
  let pair : (shuffle e).Ω × (shuffle e).Key → _ := fun (z, i, _) => (i, a.value z.1)
  have term (i α) : (N.size F fun z => if pair z = (i, α) then guessWeight e Ne z else 0) ≤
      exp (a.P + σ.bound R B) := by
    obtain rfl | ne := eq_or_ne i α
    · simp +contextual [pair, guessWeight, exp_nonneg, ← Pi.zero_def]
    grw [exp_add, ← small i α ne]
    convert! size_guessWeight_le i α using 3
    simp +contextual [pair, guessWeight, ne]
  have wrong := calc N.size F (guessWeight e Ne)
    _ ≤ exp (a.P + σ.bound R B) * exp (F.ghzRateOn N.support * log (card (a.Value × a.Value))) :=
        size_le_mul_exp_of_fibres F pair (card_le_univ _) (exp_nonneg _) fun _ _ => term ..
    _ ≤ exp (b + (x + 1)) := by
        grw [rate, ← exp_add, bound_eq, ← large, ← F.ghzRateOn_nonneg B]
        simp [log_mul, two_mul, add_mul, mul_add]
  have diff : guessWeight e Eq = fun z => (shuffle e).weight z.1 - guessWeight e Ne z := by
    funext (z, i, _)
    by_cases right : i = a.value z.1 <;> simp [guessWeight, right]
  refine lt_irrefl _ <| calc exp (b + (x + 1)) * exp (F.ghzRateOn 𝒩.region * log 2)
    _ = exp (a.P + F.ghzRateOn B * a.logCard + (F.ghzRateOn 𝒩.region * log 2 + 1)) *
          exp (σ.bound R B + x) := by
        simp only [bound_eq, ← exp_add]
        ring_nf
    _ < N.size F (guessWeight e Eq) := by
        grw [breaks, show _ ≤ _ from gains, mul_le_size_guessWeight_eq]
        exact size_nonneg ..
    _ ≤ exp (b + (x + 1)) * exp (F.ghzRateOn N.support * log 2) := diff ▸ size_sub_le F all.le wrong
    _ ≤ _ := by grw [rate]

def exchange {A M : Type} (i : A) : Equiv.Perm ((A → M) × M) :=
  Function.Involutive.toPerm (fun x => (update x.1 i x.2, x.1 i)) fun _ => by simp

theorem size_pad_le (tight : 𝒩.IsTight (R ⊔ B)) (convex : Convex ℝ (R ∪ B : Set Plane))
    (hR : 𝒩.copies ≤ R) {A : Type} [Fintype A] {i α : A} (ne : i ≠ α) :
    let τ := σ.pad (A → σ.Value)
    τ.size R B ((exchange i).symm ∘ exchange α) ≤ exp (τ.bound R B) := by
  intro τ
  let U := A → σ.Value
  let N := ((constOn R (⊥ : Setoid U)).prod (σ.told (R ⊔ B))).prod (constOn B (⊥ : Setoid σ.Key))
  let Rest := {j // j ≠ i} → σ.Value
  let c : (U × σ.Ω) × σ.Key → Rest × σ.Hash := fun ((u, _), κ) => ((u ·), σ.hash κ (u i))
  have knows : ∀ p ∈ R, p ∈ B → N.partitionAt p ≤ .ker c := by
    rintro p left right ⟨⟨u, ω⟩, κ⟩ ⟨⟨u', ω'⟩, κ'⟩ ⟨⟨table, -⟩, key⟩
    obtain rfl : u = u' := table left
    obtain rfl : κ = κ' := key right
    rfl
  have seen (u : U) (v) :
      (exchange i).symm (exchange α (u, v)) = (update (update u α v) i (u α), u i) :=
    Prod.ext rfl (show update u α v i = _ by simp [ne])
  have finer (p) : (N.refineByFibres c B).partitionAt p ≤
      (τ.layout R B ((exchange i).symm ∘ exchange α)).partitionAt p := by
    rintro ⟨⟨u, ω⟩, κ⟩ ⟨⟨u', ω'⟩, κ'⟩ ⟨⟨sample, key : p ∈ B → κ = κ'⟩, told⟩
    obtain ⟨table : p ∈ R → u = u', old, value : p ∈ R ⊔ B → σ.value ω = σ.value ω'⟩ := sample
    refine ⟨⟨?spread, fun hp => ?onR⟩, fun hp => Prod.ext (key hp) ?onB⟩
    case spread =>
      have copied : (label 𝒩 U).spread.partitionAt p u u' :=
        partitionAt_spread_label.2 (table <| hR ·)
      exact fun q hq => ⟨copied q hq, old q hq⟩
    case onR => exact Prod.ext (table hp) (value (.inl hp))
    case onB =>
      obtain ⟨others, hashed⟩ : (∀ j ≠ i, u j = u' j) ∧ σ.hash κ (u i) = σ.hash κ' (u' i) :=
        (Prod.mk.inj (told hp)).imp_left fun eq j hj => congrFun eq ⟨j, hj⟩
      have same (v) : update (update u α v) i (u α) = update (update u' α v) i (u' α) := by grind
      simp [τ, seen, hashed, value (.inr hp), same]
  let V := F.ghzRateOn
  let x := V R * log (card U) + (σ.P + (V (R ⊔ B) - 𝒩.𝒱.massCoeff) * σ.logCard) +
    V B * log (card σ.Key)
  let y := (V (R ⊔ B) - V R) * log (card (Rest × σ.Hash))
  have product : N.size F (τ.weight ·.1) ≤ exp x := by
    grw [exp_add, exp_add, ← tight σ.toMessage, size_prod_constOn_le, ← size_constOn F R,
      ← size_prod]
    rfl
  have total : x + y = τ.bound R B := by
    have table : log (card U) = σ.logCard + log (card Rest) := by
      simp [Fintype.card_congr (.funSplitAt i σ.Value), log_mul, -Fintype.card_pi, U, Rest]
    have values : τ.logCard = log (card U) + σ.logCard := by
      simp [τ, U, logCard, log_mul, -Fintype.card_pi]
    have hashes : log (card τ.Hash) = log (card (Rest × σ.Hash)) + σ.logCard := by
      simp [τ, U, log_mul, -Fintype.card_pi] at table ⊢
      linarith
    have liouville : τ.P = 𝒩.𝒱.massCoeff * log (card U) + σ.P := by simp [τ, U, -Fintype.card_pi]
    rw [bound, values, hashes, liouville]
    ring
  calc τ.size R B ((exchange i).symm ∘ exchange α)
    _ ≤ (N.refineByFibres c B).size F (τ.weight ·.1) := size_le_of_partitionAt F finer
    _ ≤ N.size F (τ.weight ·.1) * exp y := size_refineByFibres_le_of_convex F convex knows
    _ ≤ exp (τ.bound R B) := by grw [product, ← exp_add, total]

end HashedMessage

open HashedMessage in
theorem IsTight.or_hasExponent [F.IsHomogeneous] {R B : NonemptyCompacts Plane}
    (tight : 𝒩.IsTight (R ⊔ B))
    (convex : Convex ℝ (R ∪ B : Set Plane)) (hR : 𝒩.copies ≤ R) (inside : R ⊔ B ≤ 𝒩.region) :
    𝒩.IsTight R ∨ 𝒩.HasExponent B (F.ghzRateOn B) := by
  refine or_iff_not_imp_right.2 fun fails => ?_
  obtain ⟨a, breaks⟩ := not_forall.1 (mt (.of_le_add (F.ghzRateOn 𝒩.region * log 2 + 1)) fails)
  let w := 2 * F.ghzRateOn 𝒩.region * a.logCard
  let δ := F.ghzRateOn (R ⊔ B) - F.ghzRateOn R
  have bounded (n : ℕ) (σ : 𝒩.HashedMessage) (x) (large : w ≤ x) (gains : σ.Gains R B x) :
      x + n ≤ δ * σ.logCardSubLogCardHash := by
    induction n generalizing σ x with
    | zero => simpa using gains.le tight
    | succ n ih =>
      let τ := shuffle (σ := σ.pad (a.Value → σ.Value)) exchange
      have more : τ.Gains R B (x + 1) := gains_shuffle (gains.pad _) inside (not_le.1 breaks) large
        fun _ _ => size_pad_le tight convex hR
      have same : τ.logCardSubLogCardHash = σ.logCardSubLogCardHash := by simp [τ, logCardSubLogCardHash, logCard, log_mul]
      simpa [same, add_assoc, add_comm (1 : ℝ)] using ih τ _ (large.trans (lt_add_one x).le) more
  refine .of_le_add w fun c => le_of_not_ge fun large => ?_
  let σ : 𝒩.HashedMessage := { c with Key := Unit, Hash := Unit, hash := 0 }
  have gains : σ.Gains R B w :=
    .trans (by simpa [σ, bound] using large) <| size_le_of_isSimulatedBy F
    (.of_equiv (Equiv.prodPUnit _).symm (fun _ => rfl) fun _ _ _ => And.left)
  obtain ⟨n, hn⟩ := exists_nat_gt (δ * σ.logCardSubLogCardHash - w)
  linarith [bounded n σ w le_rfl gains]

end Gaussian.PointedSpread
