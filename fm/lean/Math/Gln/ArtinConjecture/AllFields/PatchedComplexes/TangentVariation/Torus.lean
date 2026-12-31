import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.Boundary
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Reflection.StalkReflection
namespace ArtinAllFields.CyclicPatchedModules.TangentVariation
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H} {v : S.primes} {i : Fin (n + 2)} {s : σ.B →+* σ.B}

theorem u_sub (h) : σ.u i (S.incl v.1 h) - σ.u j.succ (S.incl v.1 h) =
    σ.δ.chr (S.emb j.succ (S.incl v.1 h)) * (σ.δ.chr (S.coroot v i j.succ h) - 1 : σ.B) := by
  rw [mul_sub, ← Units.val_mul, ← map_mul, show S.coroot v i j.succ h = S.emb i (S.incl v.1 h) / S.emb j.succ (S.incl v.1 h) from rfl,
    mul_div_cancel, Spot.u, Spot.u]; ring

theorem coll_le {K} : σ.coll v i ≤ K ↔ ∀ h, (σ.δ.chr (S.coroot v i j.succ h) - 1 : σ.B) ∈ K := by
  simp only [Spot.coll, Ideal.span_le, Set.range_subset_iff, u_sub, SetLike.mem_coe, Ideal.unit_mul_mem_iff_mem _ (Units.isUnit _)]

theorem coll_eq : σ.coll v i = (augIdeal O (Set.range (S.coroot v i j.succ))).map σ.δ := eq_of_forall_ge_iff fun K => by
  rw [coll_le, Pt.map_augIdeal, Ideal.span_le, Set.image_subset_iff, Set.range_subset_iff]; rfl

theorem coll_le_of (sp : σ.IsReflectionTransition v i s) {K} (h : ∀ b, s b - b ∈ K) : σ.coll v i ≤ K := coll_le.2 fun x => by
  have e := congrArg (fun y : Pt O _ σ.B => (y.chr (S.emb j.succ (S.incl v.1 x)) : σ.B)) sp.map
  have e₁ a : S.emb j.succ a j.succ = a := Pi.mulSingle_eq_same (M := fun _ => S.H) _ _
  have e₂ a : S.emb j.succ a i = 1 := Pi.mulSingle_eq_of_ne (M := fun _ => S.H) sp.lt.ne _
  simp only [Pt.coe_chr_map, Pt.chr_pull, ArtinAllFieldsProofs.ConjugatedBruhatMaps.perm_swap, e₁, e₂, div_one, proj_incl, map_mul, Units.val_mul] at e
  have := h (σ.δ.chr (S.emb j.succ (S.incl v.1 x)))
  rwa [e, ← mul_sub_one, Ideal.unit_mul_mem_iff_mem _ (Units.isUnit _)] at this

theorem off_all (sp : σ.IsReflectionTransition v i s) {𝔓 : Ideal σ.B} [pr : 𝔓.IsPrime] (le : σ.coll v i ≤ 𝔓) (off : σ.Off (n + 2) 𝔓) :
    ∃ b ∈ bdryAll S O (n + 2), σ.δ b ∉ 𝔓 := by
  by_contra! h
  obtain ⟨I, fam, l⟩ := (bdryAll_le_iff (pr.comap σ.δ)).1 h
  obtain ⟨J, e⟩ := sp.families I fam (l.trans (Ideal.comap_mono (le_maximalIdeal pr.ne_top)))
  obtain ⟨r, pos, lt, card⟩ := fam
  obtain rfl : J.card = r := by obtain e | ⟨-, e⟩ := e v <;> simp [← card v, e, Finset.card_image_of_injective _ (Equiv.injective _)]
  rw [Spot.Off, show head S (n + 2) (n + 2) = .id _ from ContinuousMonoidHom.ext fun _ => funext fun i => dif_pos i.2, Pt.pull_id] at off
  refine off (Ideal.map_le_of_le_comap ((pr.comap σ.δ).prod_le.2 ⟨J, Finset.mem_filter.2
    ⟨Finset.mem_univ _, by rintro rfl; simp at pos, by rintro rfl; simp at lt⟩, ?_⟩))
  obtain ev | ⟨-, ev⟩ := e v
  · rwa [← show I = fun _ => J from funext fun w => (e w).elim id fun h => h.1 ▸ ev]
  refine augIdeal_le.2 (Set.forall_mem_image.2 fun a ha => ?_)
  have : S.torusElementOfFamily (fun _ => J) a = S.perm v (.swap i j.succ) (S.torusElementOfFamily I a) := funext fun k => S.ext_proj fun w => by
    change S.proj w (S.part _ a) = S.proj w (S.part _ (S.part _ a) * S.part _ (S.part _ a))
    obtain rfl | ne := eq_or_ne w v
    · simp [proj_part, ev]
    · simp [proj_part, ne, (e w).resolve_right fun h => ne h.1]
  rw [this, ArtinAllFieldsProofs.ConjugatedBruhatMaps.perm_swap, map_mul, show ∀ x y : S.𝔸 O (n + 2), x * y - 1 = x * (y - 1) + (x - 1) by intros; ring]
  exact add_mem (Ideal.mul_mem_left _ _ (by rw [Ideal.mem_comap, map_sub, map_one]; exact coll_le.1 le _)) (augIdeal_le.1 l _ ⟨a, ha, rfl⟩)

theorem tors_le {N : ℕ} {𝔠 𝔓 : Ideal (S.𝔸 O N)} (pr : 𝔠.IsPrime) (_ : 𝔓.IsPrime) (le : 𝔠 ≤ 𝔓) (hp : (p : S.𝔸 O N) ∉ 𝔓) (h : tors O _ ≤ 𝔓) :
    tors O _ ≤ 𝔠 := augIdeal_le.2 fun t ht => by
  obtain ⟨k, e⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) (show IsOfFinOrder t from ht)
  refine (pr.mem_or_mem_of_mul_eq_zero ((mul_geom_sum (of O t) (p ^ k)).trans (by rw [← map_pow, e]; simp))).resolve_right fun m => hp ?_
  have := Ideal.Quotient.eq_zero_iff_mem.2 (le m)
  simp only [map_sum, map_pow, Ideal.Quotient.eq.2 (augIdeal_le.1 h t ht)] at this
  simp at this
  exact Ideal.Quotient.eq_zero_iff_mem.1 this.1

theorem fixed_of_through {N : ℕ} (av : ∀ g, S.proj v (c g) = 1) {z : List (S.LevelClassGroup → S.𝔸 O N)} (h : Through c z) (i k) {l} (hl : l ∈ z) :
    push O (S.perm v (.swap i k)) ∘ l = l := funext fun g => by
  obtain ⟨μ, e : push O _ μ = _⟩ := h l hl g
  rw [Function.comp, ← e, push_push, show (S.perm v (.swap i k)).comp (torMap N c) = torMap N c from ContinuousMonoidHom.ext fun t =>
    (ArtinAllFieldsProofs.ConjugatedBruhatMaps.perm_swap ..).trans (mul_eq_left.2 (by change S.coroot _ _ _ (S.proj v (c _ / c _)) = 1; simp [av]))]

end ArtinAllFields.CyclicPatchedModules.TangentVariation
