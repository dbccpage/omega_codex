import Gln.AnabelianGeometry.CoveringTowers.Surface.Schreier
import Gln.AnabelianGeometry.CoveringTowers.Surface.Similitude

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Schreier

theorem Schreier.index_dvd {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    {V : Subgroup Γ} (hV : IsClosed (V : Set Γ)) {a : Γ} (hgen : TopologicallyGenerates (insert a (V : Set Γ)))
    {m : ℕ} (hm : m ≠ 0) (hpow : a ^ m ∈ V) (hconj : ∀ v ∈ V, a * v * a⁻¹ ∈ V) : V.index ∣ m := by
  let S : Submonoid Γ :=
    { carrier := {u | ∀ v ∈ V, u * v * u⁻¹ ∈ V}
      one_mem' := by simp
      mul_mem' := fun h h' v hv => by simpa [mul_assoc] using h _ (h' v hv) }
  have hVS {u} (hu : u ∈ V) : u ∈ S := fun v hv => mul_mem (mul_mem hu hv) (inv_mem hu)
  have hS : IsClosed {u | ∀ v ∈ V, u * v * u⁻¹ ∈ V} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ => hV.preimage (by fun_prop)
  have hinv : a⁻¹ ∈ S := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    simpa [pow_succ'] using S.mul_mem (S.pow_mem (x := a) hconj m) (hVS (inv_mem hpow))
  have hle : (Subgroup.closure (insert a (V : Set Γ)) : Set Γ) ⊆ S := fun u hu => by
    induction hu using Subgroup.closure_induction'' with
    | mem u hu => exact hu.elim (· ▸ hconj) hVS
    | inv_mem u hu => exact hu.elim (· ▸ hinv) fun hu => hVS (inv_mem hu)
    | one => exact S.one_mem
    | mul _ _ _ _ h h' => exact S.mul_mem h h'
  have : V.Normal := ⟨fun v hv u => closure_minimal hle hS (hgen u) v hv⟩
  have ha : (a : Γ ⧸ V) ^ m = 1 := (QuotientGroup.eq_one_iff _).2 hpow
  have hfin := (isOfFinOrder_iff_pow_eq_one.2 ⟨m, Nat.pos_of_ne_zero hm, ha⟩).finite_zpowers
  rw [Subgroup.index, ← orderOf_eq_card_of_forall_mem_zpowers (g := (a : Γ ⧸ V))]
  · exact orderOf_dvd_of_pow_eq_one ha
  refine (hgen.image _ (Profinite.quotientMap_surjective V)).mem (Set.Finite.isClosed hfin) ?_
  rintro _ ⟨v, rfl | hv, rfl⟩
  · exact Subgroup.mem_zpowers _
  · exact ⟨0, by simpa using ((QuotientGroup.eq_one_iff v).2 hv).symm⟩

namespace SurfaceGroup

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

omit [Fact p.Prime] in
variable {p} in
theorem range_le_of_gen_mem {g : ℕ} {E : Type*} [Group E] [TopologicalSpace E]
    (θ : SurfaceGroup p g →ₜ* E) {V : Subgroup E} (hV : IsClosed (V : Set E))
    (h : ∀ i, θ (gen p g i) ∈ V) : θ.toMonoidHom.range ≤ V := by
  rintro _ ⟨u, rfl⟩
  exact (topologicallyGenerates p g).mem (U := V.comap θ.toMonoidHom) (hV.preimage θ.continuous)
    (Set.range_subset_iff.2 h) u

def cyclicCover : SurfaceGroup p (p * n + 1) →ₜ* SurfaceGroup p (n + 1) :=
  lift p (schreierGen p (gen p (n + 1))) <| by rw [surfaceRelator_schreierGen] <;> simp

@[simp]
theorem cyclicCover_gen (i : Fin (p * n + 1) ⊕ Fin (p * n + 1)) :
    cyclicCover p n (gen p _ i) = schreierGen p (gen p (n + 1)) i := lift_gen ..

theorem cyclicCover_injective : Function.Injective (cyclicCover p n) := by
  refine (injective_iff_map_eq_one _).2 fun u hu => Profinite.eq_one_of_forall_mem fun N => ?_
  let H := SurfaceGroup p (p * n + 1) ⧸ N.toSubgroup
  let f : _ →ₜ* H := Profinite.quotientMap N.toSubgroup
  obtain ⟨x, hx, hentry⟩ := exists_induced (m := p) (y := fun i => f (gen p _ i))
    (by rw [← map_surfaceRelator, surfaceRelator_gen, map_one])
  let : TopologicalSpace (H ≀ᵣ Multiplicative (ZMod p)) := ⊥
  have : DiscreteTopology (H ≀ᵣ Multiplicative (ZMod p)) := ⟨rfl⟩
  obtain ⟨e, he : Nat.card H = _⟩ := IsProP.exists_index_eq p N.isOpen
  have : IsProP p (H ≀ᵣ Multiplicative (ZMod p)) := .of_isPGroup <| .of_card (n := e * p + 1) <| by
    simp [RegularWreathProduct.card, he, pow_succ, pow_mul]
  have : HasEntry (lift p x hx (cyclicCover p n u)) 0 0 (f u) := by
    refine range_le_of_gen_mem (((lift p x hx).comp (cyclicCover p n)).prod f) (V := entryGraph H 0)
      (isClosed_discrete _) (fun i => ?_) ⟨u, rfl⟩
    change HasEntry (lift p x hx (cyclicCover p n _)) 0 0 (f _)
    simpa only [cyclicCover_gen, map_schreierGen, lift_gen] using hentry i
  rw [hu, map_one] at this
  exact (QuotientGroup.eq_one_iff u).1 this.2.symm

theorem index_range_cyclicCover_dvd : (cyclicCover p n).toMonoidHom.range.index ∣ p := by
  set V := (cyclicCover p n).toMonoidHom.range
  have hV : IsClosed (V : Set (SurfaceGroup p (n + 1))) :=
    (isCompact_range (cyclicCover p n).continuous).isClosed
  have hmem (i) : schreierGen p (gen p (n + 1)) i ∈ V := ⟨_, cyclicCover_gen p n i⟩
  have hrest (l) : gen p (n + 1) (rest l) ∈ V := by simpa using hmem (sheet 0 l)
  set a := gen p (n + 1) (.inl 0) with ha
  have hpow : a ^ p ∈ V := hmem (.inl 0)
  refine index_dvd hV ((topologicallyGenerates p _).mono (Set.range_subset_iff.2 ?_)) (NeZero.ne p) hpow ?_
  · exact rest_cases (.inl rfl) (.inr (hmem (.inr 0))) fun l => .inr (hrest l)
  rintro _ ⟨u, rfl⟩
  refine range_le_of_gen_mem ((Profinite.conjMap a).comp (cyclicCover p n)) hV (fun i => ?_) ⟨u, rfl⟩
  change a * cyclicCover p n _ * a⁻¹ ∈ V
  rw [cyclicCover_gen]
  induction i using sheet_cases with
  | inl => rwa [schreierGen_inl, ← ha, (Commute.self_pow a p).mul_inv_cancel]
  | inr =>
    rw [schreierGen_inr, ha, conj_inr (surfaceRelator_gen p _)]
    exact mul_mem (inv_mem (relator_mem hrest)) (hmem (.inr 0))
  | sheet j l =>
    suffices a ^ (j.1 + 1) * gen p (n + 1) (rest l) * (a ^ (j.1 + 1))⁻¹ ∈ V by
      simpa [pow_succ', mul_assoc] using this
    obtain hj | hj := (Nat.add_one_le_iff.2 j.2).lt_or_eq
    · simpa using hmem (sheet ⟨_, hj⟩ l)
    · rw [hj]
      exact mul_mem (mul_mem hpow (hrest l)) (inv_mem hpow)

variable {p n} {g : ℕ}

theorem range_cyclicCover {U : Subgroup (SurfaceGroup p (n + 1))}
    (hU : IsOpen (U : Set (SurfaceGroup p (n + 1)))) (hp : U.index = p)
    (h : ∀ i ≠ .inl 0, gen p (n + 1) i ∈ U) : (cyclicCover p n).toMonoidHom.range = U := by
  have hN : U.Normal := Subgroup.normalizer_eq_top_iff.1 <| top_unique <|
    (isOpenIn_top_iff.2 hU).le_normalizer_of_relIndex_eq p isClosed_univ (by simpa)
  have hle : (cyclicCover p n).toMonoidHom.range ≤ U := by
    refine range_le_of_gen_mem _ (U.isClosed_of_isOpen hU) (sheet_cases ?_ ?_ fun j l => ?_)
    · simpa [hp] using U.pow_index_mem (gen p _ (.inl 0))
    · simpa using h (.inr 0)
    · simpa using hN.conj_mem _ (h _ (rest_ne l)) _
  have := index_range_cyclicCover_dvd p n
  rw [← Subgroup.relIndex_mul_index hle, hp] at this
  exact hle.antisymm <| Subgroup.relIndex_eq_one.1 <| Nat.dvd_one.1 <|
    Nat.dvd_of_mul_dvd_mul_right (NeZero.pos p) (by rwa [one_mul])

theorem exists_range_cyclicCover {U : Subgroup (SurfaceGroup p (n + 1))}
    (hU : IsOpen (U : Set (SurfaceGroup p (n + 1)))) (hp : U.index = p) :
    ∃ φ : SurfaceGroup p (n + 1) →ₜ* SurfaceGroup p (n + 1), Function.Bijective φ ∧
      (φ.comp (cyclicCover p n)).toMonoidHom.range = U := by
  obtain ⟨φ, hφ⟩ := exists_equiv_gen_mem_iff hU hp 0
  refine ⟨φ, φ.bijective, (MonoidHom.range_comp φ.toMonoidHom (cyclicCover p n).toMonoidHom).trans ?_⟩
  rw [range_cyclicCover (U := U.comap φ.toMonoidHom) (hU.preimage φ.continuous)
    ((U.index_comap_of_surjective φ.surjective).trans hp) fun i => (hφ i).2]
  exact U.map_comap_eq_self_of_surjective φ.surjective

theorem exists_embedding (hg : 1 ≤ g) {U : Subgroup (SurfaceGroup p g)}
    (hU : IsOpen (U : Set (SurfaceGroup p g))) :
    ∃ θ : SurfaceGroup p ((g - 1) * U.index + 1) →ₜ* SurfaceGroup p g, Function.Injective θ ∧
      θ.toMonoidHom.range = U := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hg
  obtain ⟨e, he⟩ := IsProP.exists_index_eq p hU
  rw [he, Nat.add_sub_cancel]
  clear hg
  induction e generalizing n with
  | zero =>
    rw [pow_zero, mul_one, Subgroup.index_eq_one.1 he]
    exact ⟨.id _, Function.injective_id, MonoidHom.range_eq_top.2 Function.surjective_id⟩
  | succ e ih =>
    have hne : U ≠ ⊤ := fun h => (Nat.one_lt_pow e.succ_ne_zero (Fact.out : p.Prime).one_lt).ne'
      (he ▸ Subgroup.index_eq_one.2 h)
    obtain ⟨V, hUV, -, hV⟩ := (isOpenIn_top_iff.2 hU).exists_le_relIndex_eq_prime p isClosed_univ hne
    rw [Subgroup.relIndex_top_right] at hV
    obtain ⟨φ, hφ, hrange⟩ := exists_range_cyclicCover (Subgroup.isOpen_mono hUV hU) hV
    set ψ := φ.comp (cyclicCover p n)
    obtain ⟨θ, hθ, hθU⟩ := ih (p * n) (U := U.comap ψ.toMonoidHom) (hU.preimage ψ.continuous) <| by
      rw [← Subgroup.relIndex_mul_index hUV, hV, pow_succ] at he
      rw [Subgroup.index_comap, hrange, Nat.eq_of_mul_eq_mul_right (NeZero.pos p) he]
    rw [(by ring : n * p ^ (e + 1) = p * n * p ^ e)]
    refine ⟨ψ.comp θ, (hφ.1.comp (cyclicCover_injective p n)).comp hθ,
      (MonoidHom.range_comp ψ.toMonoidHom θ.toMonoidHom).trans ?_⟩
    rw [hθU, Subgroup.map_comap_eq_self (hrange ▸ hUV)]

end SurfaceGroup

end MainClauses.AnabelianReciprocity.Tower
