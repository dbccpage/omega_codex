import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.Above
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.Frames
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.InitialPoints₂
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O X : Type} [CommRing O] [IsCoef p O] [CommRing X] [IsLocalRing X]
  {Th : Theory E O} {S : F.Lev} {n : ℕ} {b : Frame F} {x : Pt O (S.Tor (n + 1)) X}

section
variable {𝒜 : Base O n b S} {c : 𝒜.A →+* X} (h : Ready n b S) (e : (maximalIdeal X).comap c = 𝒜.AugmentationIdealModP)
include h e

theorem isSeed : (pt c).IsSeed := h.seed _ (by
  change (RingHom.ker ((residue X).comp c)).comap 𝒜.ι = _
  rw [ker_res, e]
  exact ArtinAllFields.Sheet.comap_map_of_flat 𝒜.flat h.isPrime_I0 (normal 𝒜 h.toClean).1.ne_top)

theorem generic (s : 𝒜.Sends c x) : Minimal S.IsSeedPt x.centre ∧ S.IsChain (S.ratios x.centre) ∧ S.IsRegularPt x.centre := by
  have d := dict s le_rfl h.toOk
  rw [at_self] at d
  refine ⟨?_, by rw [d.2.1]; exact (isSeed h e).chain, fun I u v => (isSeed h e).regular I ((d.2.2 I).1 ⟨u, v⟩)⟩
  rw [← show RingHom.ker (x.map (residue X)) = x.centre from ker_res x]
  exact h.toSeeded.minimal_seed 𝒜.ι (s.torus.map (residue X)) (fun w m d i => (residue_eq_zero_iff _).2 (s.order w m d i)) 𝒜.flat
    (by rw [← ringJacobson_eq_maximalIdeal]; exact 𝒜.max) 𝒜.res ((ker_res c).trans e)
end

def par (x : Pt O (S.Tor (n + 1)) X) (a : Fin n → S.H) : Fin (n + 1) → X := Fin.cons (p : X) fun j => (x.chr (S.emb j.succ (a j)) : X) - 1

theorem sheet_coord (P : Th.ComplexesTheorems) (hS : S.Large) (h : Th.IsSheet (.univ O _) x) (min : Minimal S.IsSeedPt x.centre) {a : Fin n → S.H}
    (ha : ∀ j, S.IsChartUnit x.centre j.succ (a j)) : IsCoord (par x a) ∧ ideal (par x a) = maximalIdeal X ∧ (S.eis O _).map x = maximalIdeal X := by
  have on : Th.IsPointOfSheet x := h.on
  have le : (S.eis O _).map x ≤ maximalIdeal X := Ideal.map_le_of_le_comap on.near.seed.eis_le
  have e : ideal (par x a) = (S.eis O _).map x := le_antisymm
    (Box.ideal_le.2 (Fin.cases (by simpa [par] using Ideal.mem_map_of_mem x p_mem_eis) fun j => by
      simpa [par, Pt.coe_chr] using Ideal.mem_map_of_mem x ((eis_le_iff.1 le_rfl).2 j.succ _ (ha j).1)))
    (Ideal.map_le_of_le_comap (sup_le ((Ideal.span_singleton_le_iff_mem _).2 (by rw [Ideal.mem_comap, map_natCast]; exact Box.mem_ideal (par x a) 0))
      (iSup_le fun i => Ideal.le_comap_of_map_le ((P.globalCharacterIdeal_le_sup_span hS on.near ha i).trans (sup_le (on.eq_bot.trans_le bot_le)
        (Ideal.span_le.2 (Set.image_subset_iff.2 fun j _ => Box.mem_ideal (par x a) j.succ)))))))
  have co : IsCoord (par x a) := by
    have := ArtinAllFields.Sheet.IsCoord.charP_residue (PComplete.mem_maximalIdeal p O)
    have := FFinite.of_completeNoetherianLocal p O
    obtain ⟨R, _, _, (y : Pt O _ R), g, ch, -, -, rfl, su, k⟩ := isSheet_chart P hS (δ := .univ O _) (RingHom.Flat.id _) (.of_bijective Function.bijective_id) h
    have := IsLocalHom.of_surjective g su
    have reg : ∀ s, IsRegularLocalRing (R ⧸ Th.sheet y ⊔ Ideal.span (par y a '' s)) ∧
        ∀ i ∉ s, par y a i ∉ Th.sheet y ⊔ Ideal.span (par y a '' s) ⊔ maximalIdeal R ^ 2 :=
      P.regular hS (x := y) ch (a := a) (by rw [← y.centre_map g]; exact ha)
    have pg : ∀ i, g (par y a i) = par (g.comp y) a i := Fin.cases (by simp [par]) (by simp [par, Pt.coe_chr])
    have := (reg ∅).1
    refine ⟨.of_ringEquiv ((Ideal.quotEquivOfEq (I := Th.sheet y ⊔ Ideal.span (par y a '' ∅)) (by rw [k]; simp)).trans (RingHom.quotientKerEquivOfSurjective su)),
      Box.ideal_le.1 (e.trans_le le), fun c hc i u => (reg {i}ᶜ).2 i (by simp) ?_⟩
    rw [sup_assoc, sup_comm, ← show RingHom.ker g = Th.sheet y from k, ← Ideal.comap_map_of_surjective' g su]
    simp only [Ideal.mem_comap, Ideal.map_sup, Ideal.map_pow, map_maximalIdeal_of_surjective g su, Ideal.map_span, Set.image_image, pg]
    rw [← Ideal.unit_mul_mem_iff_mem _ u]
    rw [Fintype.sum_eq_add_sum_compl i] at hc
    exact (Ideal.add_mem_iff_left _ (Ideal.mem_sup_left (sum_mem fun j hj => Ideal.mul_mem_left _ _
      (Ideal.subset_span (Set.mem_image_of_mem _ (by simpa using hj)))))).1 (Ideal.mem_sup_right hc)
  suffices (S.eis O _).map x = maximalIdeal X from ⟨co, e.trans this, this⟩
  have : ((S.eis O _).map x).IsPrime := e ▸ co.isFrame.prime
  have ce : x.centre ≤ ((S.eis O _).map x).comap x := min.2 ((min.1.iff_of_le (Ideal.comap_mono le)).2 (sup_le Ideal.le_comap_map
    (Ideal.le_comap_of_map_le ((Ideal.map_mono le_sup_right).trans ((P.sheet_sup_sums hS on.near).ge.trans
      (sup_le (on.eq_bot.trans_le bot_le) (Ideal.map_mono le_sup_right))))))) (Ideal.comap_mono le)
  refine le.antisymm fun f hf => ?_
  obtain ⟨s, hs, r, u⟩ := isSheet_dense P hS h f 1
  rw [pow_one, Pt.univ_map] at u
  rw [← Ideal.unit_mul_mem_iff_mem _ (notMem_maximalIdeal.1 hs)]
  exact (Submodule.sub_mem_iff_left _ (Ideal.mem_comap.1 (ce ((Submodule.sub_mem_iff_right _ (Ideal.mul_mem_left _ _ hf)).1 (le u))))).1 u

end ArtinAllFields.EisensteinContinuation₃.InitialPoints₂
