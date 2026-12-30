import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DistinctLeadingPrimes
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Directions
noncomputable section
namespace ArtinSoluble.C.Mix.DistinctLeadingPrimes
open Iwasawa System Expansion Lines MatRep
open PadicHodge (Qp Γ)
variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K : LimitField p} {S T U : Set (Place p)} {w z : Place p}
  {W ι : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}
  {χ : K.toSubgroup →* (𝕌 p)ˣ}

theorem exists_dir {Q U : Set (Place p)} (h : Aux.Onto K ℚ_[p] T Q) (hU : Q ⊆ U) (v : ι → Place p) (hv : ∀ i, v i ∈ T)
    (hT : IsLevel K T) (np : ∀ i, v i ∉ pPlaces p)
    (inj : ∀ i j, ∀ g ∈ K.toSubgroup, g • v i = v j → i = j) (f : ∀ i, ↥((v i).D ⊓ K) →ₜ* Multiplicative ℤ_[p])
    (hf : ∀ i, (v i).prime K ⊆ U ∨ ∀ x : ↥((v i).D ⊓ K), ↑x ∈ (v i).I → f i x = 1) :
    ∃ c ≠ 0, ∃ l ∈ V t K U, ∀ i (x : K.toSubgroup) (hx : ↑x ∈ (v i).D),
      (l (toCl _ U x)).toAdd = c * (f i ⟨x, hx, x.2⟩).toAdd := by
  let j : Multiplicative ℤ_[p] →ₜ* Multiplicative ℚ_[p] :=
    ⟨(PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.toMultiplicative, continuous_subtype_val⟩
  obtain ⟨F, h1, h2, h3⟩ := h v hv inj fun i => j.comp (f i)
  have cF := continuous_toAdd.comp F.continuous
  obtain ⟨M, M0, hM⟩ := (isCompact_range cF).isBounded.exists_pos_norm_le
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 M0) (Padic.norm_p_lt_one (p := p))
  have hb : ∀ g, ‖(p : ℚ_[p]) ^ n * (F g).toAdd‖ ≤ 1 := fun g => by
    rw [norm_mul, norm_pow, ← inv_mul_cancel₀ M0.ne']
    exact mul_le_mul hn.le (hM _ ⟨g, rfl⟩) (norm_nonneg _) (by positivity)
  obtain ⟨F', hF'⟩ : ∃ F' : K.toSubgroup →ₜ* Multiplicative ℤ_[p], ∀ g, (((F' g).toAdd : ℤ_[p]) : ℚ_[p]) = p ^ n * (F g).toAdd :=
    ⟨⟨.mk' (fun g => .ofAdd (α := ℤ_[p]) ⟨_, hb g⟩) fun a b => Subtype.ext (show (p : ℚ_[p]) ^ n * (F (a * b)).toAdd =
      p ^ n * (F a).toAdd + p ^ n * (F b).toAdd by simp [mul_add]), (continuous_const.mul cF).subtype_mk hb⟩, fun _ => rfl⟩
  obtain ⟨l, hl⟩ := Aux.exists_cl (S := U) F' fun w hw x hx => Multiplicative.toAdd.injective <| PadicInt.ext <| by
    suffices F x = 1 by simp [hF', this]
    by_cases a : w ∈ T
    · by_cases! b : ∀ i, w ∉ (v i).prime K
      · exact h2 w a b x (w.I_le_D hx)
      obtain ⟨i, b⟩ := b
      have u := (hf i).resolve_left fun k => hw (k b)
      obtain ⟨g, hg, rfl⟩ := b
      have hI := Place.mem_I_smul.1 hx
      simpa using (h1 i ((⟨g, hg⟩ : K.toSubgroup)⁻¹ * x * ⟨g, hg⟩) (Place.I_le_D _ hI)).trans (congrArg j (u _ hI))
    · exact h3 w (fun k => k.elim a fun k => hw (hU k)) x hx
  refine ⟨p ^ n, by simp [(Fact.out : p.Prime).ne_zero], l, fun w hw x hx => Multiplicative.toAdd.injective (PadicInt.ext ?_), fun i x hx => PadicInt.ext ?_⟩
  · have hw := conn_subset (mixed_subset hw)
    rw [← cl_coe, hl _ x.2, hF', h2 w (hT.pPlaces_subset hw) (fun i a => np i
      (prime_subset (isLevel_pPlaces K).stable hw (mem_prime_comm a))) _ hx]; simp
  rw [← cl_coe, hl _ x.2, hF', h1 i _ hx]; rfl

theorem steps_of_reach (hS : IsLevel K S) (hT : IsLevel K T) (k : S ⊆ T)
    (h : ∀ U, IsLevel K U → S ⊆ U → U ⊂ T → ∃ w ∈ T \ U, ∃ φ : K.toSubgroup, ∃ l ∈ V t K U, w.IsFrob K φ ∧ l (toCl _ U φ) ≠ 1) :
    Steps t K S T := by
  induction hn : nPrimes K.toSubgroup (T \ S) using Nat.strong_induction_on generalizing S with | _ n ih => ?_
  obtain rfl | lt := k.eq_or_ssubset
  · exact .refl _
  obtain ⟨w, hw, φ, l, m, hφ, hl⟩ := h S hS le_rfl lt
  refine .step hw.2 hφ m hl (ih _ (hn ▸ ?_) (hS.union (w.isPrimeSet_prime _))
    (Set.union_subset k (System.prime_subset hT.stable hw.1)) (fun U a b => h U a (Set.subset_union_left.trans b)) rfl)
  refine Set.ncard_lt_ncard ⟨Set.image_mono (Set.diff_subset_diff_right Set.subset_union_left), fun hs => ?_⟩
    (finite_primes hT.toIsPrimeSet Set.diff_subset)
  obtain ⟨v, hv, e⟩ := hs ⟨w, hw, rfl⟩
  exact hv.2 (.inr (e ▸ v.mem_prime_self _))

theorem exists_epsKer (hp : p ≠ 2) (ht : t.Good) (hK : t.Over K) (hS : IsLevel K S) (h : ∃ l ∈ V t K S, l ≠ 1) :
    ∃ l ∈ V t K S, ∃ g : K.toSubgroup, eps p g = 1 ∧ l (toCl _ S g) ≠ 1 := by
  by_cases! m : ∀ w, w ∉ above p t.mixed
  · obtain ⟨E, hE⟩ := exists_imagQuad ht hK
    exact (C.Lev.exists_dir_epsKer hp hE hS).imp fun _ h => ⟨fun w hw => (m w hw).elim, h⟩
  obtain ⟨w, hw⟩ := m
  obtain ⟨l, hl, ne⟩ := h
  obtain ⟨⟨g⟩, hg⟩ := DFunLike.ne_iff.1 ne
  change l (toCl _ S g) ≠ 1 at hg
  obtain ⟨j, hj, e⟩ := exists_mem_I_eps_eq (conn_subset (mixed_subset hw)) (eps p g)⁻¹
  obtain ⟨n, n0, -, hn⟩ := K.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero j
  refine ⟨l, hl, g ^ n * ⟨_, hn⟩, by simp [e], ?_⟩
  rw [map_mul, map_mul, hl w hw ⟨_, hn⟩ (pow_mem (w.I_le_D hj) n)]; simpa [n0.ne'] using hg

theorem exists_open (hp : p ≠ 2) (ht : t.Good) (hK : t.Over K) (hT : IsLevel K T) {O : Set K.toSubgroup} (o : IsOpen O)
    (h : ∃ g ∈ O, eps p g = 1) : ∃ A ⊆ O, IsOpen A ∧ (∃ g ∈ A, eps p g = 1) ∧
      ∀ S ∈ {S | S ⊆ T ∧ IsLevel K S}, (∃ l ∈ V t K S, l ≠ 1) → ∀ g ∈ A, ∃ l ∈ V t K S, l (toCl _ S g) ≠ 1 := by
  have fin : {S | S ⊆ T ∧ IsLevel K S}.Finite := by
    refine ((Set.Finite.finite_subsets (finite_primes hT.toIsPrimeSet subset_rfl)).image Set.sUnion).subset fun S h => ?_
    exact ⟨_, Set.image_mono h.1, (Set.sUnion_subset (Set.forall_mem_image.2 fun _ => prime_subset h.2.stable)).antisymm
      fun w hw => ⟨_, ⟨w, hw, rfl⟩, w.mem_prime_self _⟩⟩
  obtain ⟨𝒮, e𝒮⟩ := exists_eq' (a' := {S | S ⊆ T ∧ IsLevel K.toSubgroup S})
  rw [e𝒮] at fin ⊢
  refine Set.Finite.induction_on_subset 𝒮 fin ⟨O, le_rfl, o, h, by simp⟩ ?_
  rintro S s hS - - ⟨A, le, o, ⟨g, hg, e⟩, H⟩
  by_cases d : ∃ l ∈ V t K S, l ≠ 1
  swap; exact ⟨A, le, o, ⟨g, hg, e⟩, Set.forall_mem_insert.2 ⟨(absurd · d), H⟩⟩
  obtain ⟨l, hl, a, ea, la⟩ := exists_epsKer hp ht hK (e𝒮.ge hS).2 d
  refine ⟨A ∩ {x | l (toCl _ S x) ≠ 1}, fun _ h => le h.1, o.inter (isOpen_ne.preimage (l.comp (toCl _ S)).continuous), ?_,
    Set.forall_mem_insert.2 ⟨fun _ g h => ⟨l, hl, h.2⟩, fun S a b g h => H S a b g h.1⟩⟩
  by_cases c : l (toCl _ S g) = 1
  swap; exact ⟨g, ⟨hg, c⟩, e⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (g * ·) ⁻¹' A) (o.preimage (by fun_prop)) (by simpa)
  obtain ⟨n, n0, -, hn⟩ := N.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite a
  exact ⟨g * a ^ n, ⟨hN hn, by simpa [c, n0.ne'] using la⟩, by simp [e, ea]⟩

end ArtinSoluble.C.Mix.DistinctLeadingPrimes
