import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part08

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
theorem q8_of (q4 : Q4) (q5 : Q5) (q7 : Q7) : Q8 := by
  intro p _ P _ _ _ _ _ g a b p2 sf N₀ Λ M m n x E G _ _ z K L _ is bs hG cz hK hL A hA hAe fr
  obtain ⟨φ, α, β, lc, φx, φM, φN, φab, rl⟩ := q7 p P g a b p2 sf N₀ Λ M m n x E G z K L is bs hG cz hK hL
  have Lc : L ≤ commutator G := by rw [hL, commutator_def]; exact Subgroup.commutator_mono le_rfl le_top
  have sφ : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← Subgroup.map_top_of_surjective (QuotientGroup.mk' L) (QuotientGroup.mk'_surjective L), ← cz, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨x i, φx i⟩
  have nK : K.Normal := hK ▸ Subgroup.normalClosure_normal
  have key : ∀ e : A, ∃ α' : G →* G, IntertwinesModSubgroup φ (A.subtype e) α' := fun e => by
    obtain ⟨ce, eN, eM⟩ := hAe e.1 e.2
    have hw : ∀ i, ∃ w : G, φ (e.1 (x i)) = w ∧ ∀ j, i = .inr j → w ∈ K := fun i => by
      rcases i with i | j
      · obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (φ (e.1 (x (.inl i))))
        exact ⟨w, hw.symm, fun j h => nomatch h⟩
      · obtain ⟨k, hk, e'⟩ := φN _ (eN _ (bs.2.2.2.1 j))
        exact ⟨k, e', fun _ _ => hk⟩
    choose w hw wK using hw
    obtain ⟨α', hα⟩ := fr w
    have hz : ∀ i, α' (z i) = w i := fun i => congrFun hα i
    have aK : K ≤ K.comap α' := by
      have h : Subgroup.normalClosure (Set.range (z ∘ Sum.inr)) ≤ K.comap α' := Subgroup.normalClosure_le_normal (by
        rintro _ ⟨j, rfl⟩
        show α' (z (.inr j)) ∈ K
        rw [hz]; exact wK _ j rfl)
      rwa [← hK] at h
    have aL : L ≤ L.comap α' := Subgroup.map_le_iff_le_comap.1 (by
      rw [hL, Subgroup.map_commutator]; exact Subgroup.commutator_mono le_top (Subgroup.map_le_iff_le_comap.2 aK))
    have eq := (bs.2.2.2.2.2 (G ⧸ L) (hG.to_quotient L)).2 (φ.comp e.1.toMonoidHom) ((QuotientGroup.map L L α' aL).comp φ) (lc.comp_continuous ce) (lc.comp _)
      (fun d hd => φM (eM d hd)) (fun d hd => show QuotientGroup.map L L α' aL (φ d) = 1 by rw [(φM hd : φ d = 1), map_one])
      (funext fun i => show φ (e.1 (x i)) = QuotientGroup.map L L α' aL (φ (x i)) by rw [φx, hw, QuotientGroup.map_mk, hz])
    exact ⟨α', fun y u h => (DFunLike.congr_fun eq y).trans (show QuotientGroup.map L L α' aL (φ y) = _ by rw [h, QuotientGroup.map_mk])⟩
  obtain ⟨σ, hσ⟩ := (q5 p G hG).2 P A A.subtype L φ hA Lc sφ key
  obtain ⟨ψ, lψ, hψ⟩ := q4 p P g a b p2 sf G A A.subtype σ L φ α β hG hA Lc lc sφ (fun e => ⟨(hAe e.1 e.2).1, hσ e⟩) φab rl
  exact ⟨ψ, lψ, fun i => QuotientGroup.eq.1 ((φx i).symm.trans (hψ _).1), fun d hd => (QuotientGroup.eq_one_iff _).1 ((hψ d).1.symm.trans (φM hd)),
    fun e he => ⟨(σ ⟨e, he⟩).toMonoidHom, fun y => (hψ y).2 ⟨e, he⟩⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
