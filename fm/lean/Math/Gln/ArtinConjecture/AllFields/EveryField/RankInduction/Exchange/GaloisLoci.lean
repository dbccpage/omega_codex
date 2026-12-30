import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.LociLemmas.DiagonalLoci
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.TwoFlags
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {k : ℕ}

theorem CharacterOrdering.valid (σ : CharacterOrdering D n) (b) : (σ.blk b).Valid n := LociLemmas.valid σ b _
theorem permuteCharacters_mul (σ τ : CharacterOrdering D n) : permuteCharacters O (σ * τ) = (permuteCharacters O σ).comp (permuteCharacters O τ) := LociLemmas.perm_mul σ τ

section
variable {𝔶 : Ideal (𝒰 O D.K n)} (y : IsBase A 𝔶) (hS : D.IsLevel A.set S) (U : IsUnobstructed₃ 𝔶 S) (σ : CharacterOrdering D n) {v : WildPrime D.K} {j : Fin n}
include y hS U
theorem inner_diag : Inner ((σ.blk b).locus 𝔶 S) ((σ.blk b).diag.locus 𝔶 S) 𝔶 := 
  have K := LociLemmas.ok_ordered_block_weight U σ b
  ⟨K.nice fun _ => Set.subset_univ _, K.char _, K.t _, fun v _ _ l h => (l.ne (K.sep _ v (h _))).elim⟩
variable (h : (σ.blk b).IsStep v j)
include h
theorem inner_coll : Inner ((σ.blk b).locus 𝔶 S) ((σ.blk b).coll v j 𝔶 S) 𝔶 := by
  have K := LociLemmas.ok_ordered_block_weight U σ b
  have C := K.isCol (Z := LociLemmas.NonCollisionIndices v j) h fun _ => le_rfl
  refine ⟨(K.col_nice (Z := LociLemmas.NonCollisionIndices v j) h (fun _ => le_rfl) fun _ => Set.empty_subset _).1, C.char, C.t, fun u i k l e => ?_⟩
  obtain ⟨rfl, a⟩ := C.sep u i k l.ne (e _)
  obtain ⟨rfl, rfl⟩ : i = j.castSucc ∧ k = j.succ := by have := j.castSucc_lt_succ; omega
  refine ⟨rfl, (LociLemmas.bas u).g 0, fun m => C.ent (fun h => h ⟨rfl, rfl⟩) ?_⟩
  refine (Ideal.add_mem_iff_left _ (C.ge (Ideal.mem_sup_right (Cond.Eqn.mem (.tri u ((LociLemmas.bas u).g 0) (LociLemmas.ec u j) (LociLemmas.ea u j) ?_))))).1 ?_
  · unfold LociLemmas.ea LociLemmas.ec Out; split_ifs <;> simp
  · rcases LociLemmas.edge u j with h | h <;> rw [h.1, h.2]
    exacts [m, by rwa [add_comm]]
theorem coll_step : ((σ * .step v j).blk b).coll v j 𝔶 S = (σ.blk b).coll v j 𝔶 S ∧ ∀ r, permuteCharacters O (.step v j) r - r ∈ hecke ((σ.blk b).coll v j 𝔶 S) := 
  ⟨(LociLemmas.nxt σ b v j).col_le.antisymm (LociLemmas.nxt σ b v j).symm.col_le, LociLemmas.perm_sub ((LociLemmas.ok_ordered_block_weight U σ b).isCol (Z := LociLemmas.NonCollisionIndices v j) h fun _ => le_rfl).ex⟩
theorem hecke_step : (hecke ((σ.blk b).diag.locus 𝔶 S)).comap (permuteCharacters O (.step v j)) = hecke (((σ * .step v j).blk b).diag.locus 𝔶 S) ∧
    hecke ((σ.blk b).diag.locus 𝔶 S) ≤ hecke ((σ.blk b).coll v j 𝔶 S) := by
  rw [LociLemmas.diag_eq, LociLemmas.diag_eq]
  exact ⟨(LociLemmas.ok_ordered_block_weight U σ b).comap_step h (LociLemmas.ok_ordered_block_weight U (σ * .step v j) b) (LociLemmas.nxt σ b v j), (LociLemmas.ok_ordered_block_weight U σ b).le_col h⟩
theorem distant_coll [IsNoetherianRing (_ ⧸ hecke (((σ * .step v j).blk b).locus 𝔶 S))] :
    Distant (hecke ((σ.blk b).locus 𝔶 S)) ((hecke (((σ * .step v j).blk b).locus 𝔶 S)).comap (permuteCharacters O (.step v j)))
    (hecke ((σ.blk b).coll v j 𝔶 S)) (v.1.place.locDeg D.K.G) := 
  (LociLemmas.ok_ordered_block_weight U σ b).distant_col (LociLemmas.ok_ordered_block_weight U _ b) y h (LociLemmas.nxt σ b v j) ‹_›
end

variable {𝔶 : Ideal (𝒰 O D.K (k + k + 1))} (y : IsBase A 𝔶) (hS : D.IsLevel A.set S) (U : IsUnobstructed₃ 𝔶 S) (hb : b + 2 * D.b ≤ k)
include y hS U hb
theorem distant_split [IsNoetherianRing (_ ⧸ hecke ((blk D (k + 1 + b)).locus 𝔶 S))] : ∀ 𝔠 ∈ [split D b k, (blk D b).diag],
    Distant (hecke ((blk D b).locus 𝔶 S)) ((hecke ((blk D (k + 1 + b)).locus 𝔶 S)).comap (swapParameters O D _)) (hecke (𝔠.locus 𝔶 S))
      ((k + 1) ^ 2 * ∑ᶠ v ∈ DistinguishedWildPrimes D, v.1.place.locDeg D.K.G) := 
  have H := LociLemmas.distant_half y (LociLemmas.ok_block_weight U b) (LociLemmas.ok_block_weight U (k + 1 + b)) ‹_›
  List.forall_mem_cons.2 ⟨H (fun v => {i | v ∈ DistinguishedWildPrimes D ∧ i = k}) (fun _ m => ⟨m, rfl⟩) (U.hecke_split hb),
    List.forall_mem_singleton.2 (H (fun _ => .univ) (fun _ _ => trivial) (LociLemmas.hecke_diag U hb))⟩
theorem meet_split [IsNoetherianRing (_ ⧸ hecke ((blk D b).locus 𝔶 S))] :
    sat (hecke ((blk D b).locus 𝔶 S) ⊔ (hecke ((blk D (k + 1 + b)).locus 𝔶 S)).comap (swapParameters O D _)) (hecke ((split D b k).locus 𝔶 S)) =
      hecke ((split D b k).locus 𝔶 S) := by
  have K := LociLemmas.ok_block_weight U b
  have K' := LociLemmas.ok_block_weight U (k + 1 + b)
  have I : Inner ((blk D b).locus 𝔶 S) ((split D b k).locus 𝔶 S) 𝔶 := ⟨K.nice fun _ => Set.empty_subset _, K.char _, K.t _, fun v _ _ l h => (l.ne (K.sep _ v (h _))).elim⟩
  have l' : (hecke ((blk D (k + 1 + b)).locus 𝔶 S)).comap (swapParameters O D _) ≤ hecke ((split D b k).locus 𝔶 S) := fun r m => by
    have := (U.hecke_split hb).ge (Ideal.comap_mono (K'.mono fun _ => Set.empty_subset _) (Ideal.mem_comap.1 m))
    rwa [Ideal.mem_comap, swapHecke_involutive] at this
  generalize e : (split D b k).locus 𝔶 S = 𝔭 at I l'
  have := I.prime
  have := LociLemmas.isCNL_quotient_of_nice (U.nice_all (K.a fun _ => ∅) I.toNice)
  have := FlaggedLoci.local_mk (O := O) 𝔭
  have l : hecke ((blk D b).locus 𝔶 S) ⊔ _ ≤ hecke 𝔭 := sup_le (Ideal.comap_mono I.ge) l'
  have : IsNoetherianRing (_ ⧸ hecke ((blk D b).locus 𝔶 S) ⊔ (hecke ((blk D (k + 1 + b)).locus 𝔶 S)).comap (swapParameters O D _)) := FlaggedLoci.noeth le_sup_left inferInstance
  refine LociLemmas.nakayama l fun r m => LociLemmas.mem_sq l (by simpa using I.char) m fun d t => ?_
  obtain ⟨ι, inj, hι⟩ : ∃ ι : _ ⧸ hecke 𝔭 →ₐ[O] _ ⧸ 𝔭, Function.Injective ι ∧ ∀ r, ι (mkₐ O _ r) = (mkₐ O 𝔭).comp (data O _ _) r :=
    ⟨Ideal.quotientMapₐ 𝔭 (data O _ _) le_rfl, Ideal.quotientMap_injective, fun _ => rfl⟩
  obtain ⟨u, u0, d', t', h⟩ := I.exists_tan y hS U (wt := (blk D b).wt) (K.a fun _ => ∅) rfl (d := ι.toLinearMap ∘ₗ d)
    ⟨fun a b => by simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, t.1, map_add, map_mul, hι], fun r m => by simp [t.2 r (Ideal.mem_sup_left m)]⟩
  have := LociLemmas.tan_split y K' K ((LociLemmas.ker_mk 𝔭).trans e.symm) t' (fun r m => ⟨eq_zero_iff_mem.2 (l' m), by simp [h, t.2 r (Ideal.mem_sup_right m)]⟩) (r := r) (eq_zero_iff_mem.2 m)
  exact (map_eq_zero_iff ι inj).1 ((mul_eq_zero.1 ((h r).symm.trans this)).resolve_left u0)

end ArtinAllFields.EF.RankInduction₂
