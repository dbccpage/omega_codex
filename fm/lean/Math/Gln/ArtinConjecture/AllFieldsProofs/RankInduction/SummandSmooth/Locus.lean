import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.SummandSmooth.Smooth
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.ConditionIdeals
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinAllFieldsProofs.DualNumberSmoothLocus
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal Ideal.Quotient Filter
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n c k : ℕ} {S : D.K.Lev}
  {𝔠 : Cond D.K} {𝔶 : Ideal (𝒰 O D.K n)}

theorem locus_step {𝔶 : Ideal (𝒰 O D.K n)} (h : IsBase A 𝔶) (C : Cut n) : ∀ᶠ S in far A, ∀ 𝔠 : Cond D.K, 𝔠.At 𝔶 → 𝔠.tie = ∅ →
    C.edge ∈ 𝔠.zero → RankInduction₂.summand (𝔠.locus 𝔶 S) C.c C.k = (𝔠.shift C.c).locus (RankInduction₂.summand 𝔶 C.c C.k) S := by
  have l := cut_c_add_k_le C
  filter_upwards [h.eventually_isUnobstructed, (h.summand l).eventually_isUnobstructed, eventually_smoothAt_summand h C] with S U U' SM
  intro 𝔠 hA ht hz
  have hends : ∀ j < n, j ∈ ends C.c C.k → j ∈ 𝔠.zero := fun j hj m => eq_edge_of_mem_ends C j hj m ▸ hz
  have NP := U.nice hA
  have hA' := at_shift (c := C.c) (k := C.k) hA l hends (NP.ge.trans NP.le)
  have Nd := U.nice_diag hA
  have hP : 𝔠.locus 𝔶 S ≤ sat (𝔠.diag.all O n S) 𝔶 := U.locus_le_diag hA
  haveI := NP.prime
  have e₀ : RankInduction₂.summand (𝔠.locus 𝔶 S) C.c C.k =
      sat ((𝔠.shift C.c).all O C.k S) (RankInduction₂.summand (𝔠.locus 𝔶 S) C.c C.k) := by
    have := (SM 𝔠 _ hA ht hz NP).comap_sat
    rwa [U.sat_eq hA ⟨NP.prime, le_rfl, NP.le, NP.avoids⟩] at this
  let R := RankInduction₂.summand (sat (𝔠.diag.all O n S) 𝔶) C.c C.k
  have hR : ((𝔠.shift C.c).diag).all O C.k S ≤ R :=
    (Cond.all_le_summand (𝔠 := 𝔠.diag) l hends).trans (Ideal.comap_mono (le_sat h.prime))
  have hLR : (𝔠.shift C.c).locus (RankInduction₂.summand 𝔶 C.c C.k) S ≤ R :=
    (U'.locus_le_diag hA').trans (sat_le (Nd.prime.comap _) hR (Ideal.comap_mono Nd.le))
  have NR : Nice ((𝔠.shift C.c).locus (RankInduction₂.summand 𝔶 C.c C.k) S) R (RankInduction₂.summand 𝔶 C.c C.k) :=
    ⟨Nd.prime.comap _, hLR, Ideal.comap_mono Nd.le, avoids_sub l Nd.avoids⟩
  have hQ : (𝔠.shift C.c).locus (RankInduction₂.summand 𝔶 C.c C.k) S ≤ RankInduction₂.summand (𝔠.locus 𝔶 S) C.c C.k := by
    rw [← U'.sat_eq hA' NR, e₀]
    exact sat_mono le_rfl (Ideal.comap_mono hP)
  have N₀ : Nice ((𝔠.shift C.c).locus (RankInduction₂.summand 𝔶 C.c C.k) S) (RankInduction₂.summand (𝔠.locus 𝔶 S) C.c C.k) (RankInduction₂.summand 𝔶 C.c C.k) :=
    ⟨NP.prime.comap _, hQ, Ideal.comap_mono NP.le, avoids_sub l NP.avoids⟩
  rw [← U'.sat_eq hA' N₀, ← e₀]

theorem summand_summand {c' k' : ℕ} (l : c + k ≤ n) (l' : c' + k' ≤ k) {I : Ideal (𝒰 O D.K n)}
    (t : tIdeal O D n (ends c k ∪ ends (c + c') k') ≤ I) : RankInduction₂.summand (RankInduction₂.summand I c k) c' k' = RankInduction₂.summand I (c + c') k' := by
  ext r
  have m := t (subMap_subMap (O := O) (D := D) l l' r)
  simp only [Ideal.mem_comap]
  exact ⟨fun a => by simpa using I.sub_mem a m, fun a => by simpa using I.add_mem m a⟩

theorem shift_shift (c : ℕ) : (𝔠.shift 0).shift c = 𝔠.shift c := by simp [Cond.shift, Set.preimage]

theorem shift_zero (ht : 𝔠.tie = ∅) : 𝔠.shift 0 = 𝔠 := by
  obtain ⟨a, b, c, d, e⟩ := 𝔠
  subst ht
  simp [Cond.shift]

theorem subMap_self : subMap O D.K n 0 n = AlgHom.id O (𝒰 O D.K n) := by
  haveI : IsLocalHom (AlgHom.id O (𝒰 O D.K n)) := ⟨fun _ h => h⟩
  rw [← Sol.hom_map (AlgHom.id O (𝒰 O D.K n))]
  refine congrArg (fun P => Sol.hom O P) ?_
  have hs (i : Fin (n + 1)) : sh 0 i = i := Fin.ext (by rw [sh_val (by omega)]; simp)
  have ht (t : Fin n → 𝒰 O D.K n) : blockParameter₂ 0 n t = t := funext fun j => by simp [blockParameter₂]
  have he (t : Fin n → 𝒰 O D.K n) (g : El n (𝒰 O D.K n)) : submatrixElement 0 n t g = g := by
    ext
    · simp [submatrixElement, hs]
    · simp [submatrixElement, ht]
  ext
  · rfl
  · simp [Sol.sub, Loc.sub, Par.sub, hs, Sol.map, Loc.map, Par.map]
  · simp [Sol.sub, Loc.sub, ht, Sol.map, Loc.map]
  · simp [Sol.sub, Loc.sub, he, Sol.map, Loc.map, El.map]
  · simp [Sol.sub, Loc.sub, he, Sol.map, Loc.map, El.map]
  · simp [Sol.sub, he, Sol.map, El.map]
  · simp [Sol.sub, he, Sol.map, El.map]
  · rename_i v i
    simp only [Sol.sub, he, ht, Sol.map, Function.comp, AlgHom.coe_id, id]
    rw [(Polynomial.modByMonic_eq_self_iff (Matrix.charpoly_monic _)).2
      (by rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]; exact Polynomial.degree_sum_fin_lt _)]
    simp [poly, Fin.val_inj]
  · simp [Sol.sub, he, Sol.map, El.map]
  · simp [Sol.sub, he, Sol.map, El.map]

theorem summand_locus {𝔶 : Ideal (𝒰 O D.K n)} (h : IsBase A 𝔶) (l : c + k ≤ n) : ∀ᶠ S in far A, ∀ 𝔠 : Cond D.K, 𝔠.At 𝔶 →
    𝔠.tie = ∅ → (∀ j < n, j ∈ ends c k → j ∈ 𝔠.zero) →
      RankInduction₂.summand (𝔠.locus 𝔶 S) c k = (𝔠.shift c).locus (RankInduction₂.summand 𝔶 c k) S := by
  rcases Nat.lt_or_ge (c + k) n with l₁ | l₁
  · let C : Cut n := ⟨c + k, n - (c + k) - 1, true, by omega⟩
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · let C' : Cut n := ⟨k, n - k - 1, true, by omega⟩
      filter_upwards [locus_step h C'] with S E 𝔠 hA ht hz
      exact E 𝔠 hA ht (hz k (by omega) (Or.inr (by omega)))
    have l₀ : 0 + (c + k) ≤ n := by omega
    let C₂ : Cut (c + k) := ⟨k, c - 1, false, by omega⟩
    have e₂ : C₂.c = c := Nat.sub_add_cancel hc
    filter_upwards [locus_step h C, locus_step (h.summand l₀) C₂, h.eventually_isUnobstructed] with S E E₂ U 𝔠 hA ht hz
    have z₀ : ∀ j < n, j ∈ ends 0 (c + k) → j ∈ 𝔠.zero := fun j hj m => hz j hj (Or.inr (by rcases m with m | m <;> omega))
    have NP := U.nice hA
    have t : tIdeal O D n (ends 0 (c + k) ∪ ends (0 + c) k) ≤ 𝔠.locus 𝔶 S := by
      refine (Ideal.span_le.2 ?_).trans NP.ge
      rintro _ ⟨j, hj, rfl⟩
      refine Ideal.mem_sup_right (Ideal.subset_span (Cond.Eqn.zero j ?_))
      rcases hj with m | m
      · exact z₀ _ j.2 m
      · exact hz _ j.2 (by simpa using m)
    have a : (𝔠.shift 0).At (RankInduction₂.summand 𝔶 0 (c + k)) := at_shift hA l₀ z₀ (NP.ge.trans NP.le)
    have b := E₂ (𝔠.shift 0) a rfl (show 0 + (c - 1) ∈ 𝔠.zero by
      rw [Nat.zero_add]; exact hz _ (by omega) (Or.inl (by omega)))
    rw [e₂, shift_shift] at b
    have a' : RankInduction₂.summand (𝔠.locus 𝔶 S) 0 (c + k) = (𝔠.shift 0).locus (RankInduction₂.summand 𝔶 0 (c + k)) S := E 𝔠 hA ht (hz (c + k) (by omega) (Or.inr rfl))
    rw [← a', summand_summand l₀ le_rfl (by simpa using t),
      summand_summand l₀ le_rfl (by simpa using t.trans NP.le)] at b
    simpa using b
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · obtain rfl : k = n := by omega
      refine Eventually.of_forall fun S 𝔠 _ ht _ => ?_
      rw [shift_zero ht, RankInduction₂.summand, RankInduction₂.summand, subMap_self]
      simp
    · let C₂ : Cut n := ⟨k, c - 1, false, by omega⟩
      have e₂ : C₂.c = c := Nat.sub_add_cancel hc
      filter_upwards [locus_step h C₂] with S E 𝔠 hA ht hz
      have b := E 𝔠 hA ht (hz (c - 1) (by omega) (Or.inl (by omega)))
      rwa [e₂] at b

end ArtinAllFieldsProofs.DualNumberSmoothLocus
