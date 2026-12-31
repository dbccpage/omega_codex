import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.TowerColimit.FieldChainUnion

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerColimit
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem co_main (hO : Orb_Cut) : TowerChainUnion p := by
  intro Γ E _ _ _ _ _ _ π g n x N KK _ _ ac j hπ hA hj hr hN
  have := TowerChain.as_cpt p hπ
  obtain ⟨L, _, _, ι, al, l1, l2, l3⟩ := co_lim j ac hj
  have hk : ∀ (i : ℕ) (f : π.ker), ac i (f : E) = 1 ↔ f ∈ N i := fun i => (hA i).1.2.2.2.1
  have hk' : ∀ (i : ℕ) (f : π.ker), f ∈ N i ↔ ∀ z : KK i, ac i (f : E) z = z := fun i f =>
    (hk i f).symm.trans ⟨fun h z => by rw [h]; rfl, fun h => RingEquiv.ext h⟩
  have hn : ∀ i : ℕ, (N i).Normal := fun i => by
    rw [show N i = ((ac i).comp π.ker.subtype).ker from Subgroup.ext fun f => (hk i f).symm]
    infer_instance
  have hc : ∀ i : ℕ, IsClosed (N i : Set π.ker) := fun i => by
    rw [show (N i : Set π.ker) = ⋂ z : KK i, (MulAction.stabilizer (RingAut (KK i)) z).comap
      ((ac i).comp π.ker.subtype) from Set.ext fun f => by rw [Set.mem_iInter]; exact hk' i f]
    exact isClosed_iInter fun z => Subgroup.isClosed_of_isOpen _ ((hA i).1.2.2.1.2 z)
  have ha : ∀ i : ℕ, N (i + 1) ≤ N i := fun i f hf => (hk' i f).2 fun z => (j i).injective (by
    change j i _ = j i z
    rw [hj, (hk' _ f).1 hf])
  have cap : ∀ (c : Fin n) (f : π.ker), (∀ i : ℕ, f ∈ Cyc (x c) ⊔ N i) → f ∈ Cyc (x c) ⊔ ⊥ := fun c f hf =>
    Subgroup.mem_sup_left (co_cap N hc ha hN (Subgroup.isClosed_topologicalClosure _) hf)
  refine ⟨⟨fun c h => (hA 0).2.1 c (bot_le (a := N 0) h), fun c c' f hf => ?_⟩, L, inferInstance, inferInstance, al, ?_⟩
  · have h := fun i : ℕ => (hA i).2.2 c c' f fun z hz => sup_le_sup_left (bot_le (a := N i)) _ (hf z hz)
    exact ⟨(h 0).1, cap c f fun i => (h i).2⟩
  have s1 : ∀ e : E, ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) (al e : L ≃+* L) := fun e s => by
    rw [← (ι 0).commutes, ← (ι 0).commutes, ← (hA 0).1.1 e s]
    exact l3 0 e _
  have s2 : ∀ w : L, IsOpen {e : E | al e w = w} := fun w => by
    obtain ⟨i, z, rfl⟩ := l2 w
    convert (hA i).1.2.1 z using 3 with e
    rw [l3]
    exact (ι i).injective.eq_iff
  have hlin : Lin (Qb p) (al.comp π.ker.subtype) := by
    refine ⟨fun f c => ?_, fun z => (s2 z).preimage continuous_subtype_val⟩
    have h := s1 (f : E) c
    rw [show π (f : E) = 1 from f.2] at h
    exact h
  obtain ⟨M, _, _, _, _, _, j0, hF0, hg⟩ := (hA 0).1.2.2.2.2.1
  have down : ∀ (i : ℕ) (z : KK i), (∀ f : π.ker, ac i (f : E) z = z) → ∃ m : M, ι 0 (j0 m) = ι i z := fun i => by
    induction i with
    | zero => exact fun z hz => ((hF0 z).1 hz).imp fun m hm => by rw [hm]
    | succ i ih =>
      intro z hz
      obtain ⟨w, rfl⟩ := hr i z fun f _ => hz f
      rw [l1]
      exact ih w fun f => (j i).injective (by
        change j i _ = j i w
        rw [hj, hz])
  have up : ∀ (i : ℕ) (z : KK 0), ∃ z' : KK i, ι i z' = ι 0 z := fun i z => by
    induction i with
    | zero => exact ⟨z, rfl⟩
    | succ i ih => exact ih.elim fun z' h => ⟨j i z', (l1 i z').trans h⟩
  have hF : Fix (al.comp π.ker.subtype) ((ι 0).comp j0) := fun w => by
    constructor
    · intro h
      obtain ⟨i, z, rfl⟩ := l2 w
      exact down i z fun f => (ι i).injective ((l3 i f z).symm.trans (h f))
    · rintro ⟨m, rfl⟩ f
      exact (l3 0 f _).trans (congrArg (ι 0) ((hF0 _).2 ⟨m, rfl⟩ f))
  choose O hO1 hO2 using fun i : ℕ => (hA i).1.2.2.2.2.2
  have cmp : ∀ (c : Fin n) (i : ℕ) (z : KK i), j i z ∈ (O (i + 1) c).1 ↔ z ∈ (O i c).1 := fun c i => by
    obtain ⟨M', _, _, _, _, _, j', hF', -⟩ := (hA (i + 1)).1.2.2.2.2.1
    obtain ⟨V, hV⟩ := (hO _ M' π.ker _ _ j' (hA (i + 1)).1.2.2.1 hF').2.1 (O (i + 1) c)
    let P : Place (Qb p) (KK i) := ⟨(O (i + 1) c).1.comap (j i : KK i →+* KK (i + 1)), fun s => by
      change j i _ ∈ (O (i + 1) c).1
      rw [AlgHom.commutes]
      exact (O (i + 1) c).2.1 s, fun h => V.2.2 (eq_top_iff.2 fun m _ => by
        obtain ⟨w, hw⟩ := hr i (j' m) fun f _ => (hF' _).2 ⟨m, rfl⟩ f
        have h1 : w ∈ (O (i + 1) c).1.comap (j i : KK i →+* KK (i + 1)) := h ▸ ValuationSubring.mem_top _
        rw [← hV]
        change j' m ∈ (O (i + 1) c).1
        rw [← hw]
        exact h1)⟩
    have hP : ∀ f ∈ Cyc (x c), MapsPlaceTo ((ac i).comp π.ker.subtype) f P P := fun f hf z => by
      have h := (hO1 (i + 1) c f).2 (Subgroup.mem_sup_left hf) (j i z)
      exact h.trans (by rw [show ((ac (i + 1)).comp π.ker.subtype) f (j i z) = j i (ac i f z) from (hj i f z).symm]; rfl)
    rcases hO2 i P with ⟨c', f, hf⟩ | h
    · obtain ⟨rfl, k⟩ := (hA i).2.2 c c' f⁻¹ fun z hz => (hO1 i c' _).1 fun w => by
        rw [hf w, hP z hz, hf]
        simp only [← RingAut.mul_apply, ← map_mul, inv_inv, mul_assoc, mul_inv_cancel_left]
      intro z
      have k1 := (hO1 i c _).2 (inv_mem k)
      rw [inv_inv] at k1
      obtain ⟨w, rfl⟩ := (((ac i).comp π.ker.subtype) f).surjective z
      exact (hf w).symm.trans (k1 w)
    · exact absurd (h _ (hP _ (Malnormality.self_mem_procyclic _))) ((hA i).2.1 c)
  choose P hP using fun c : Fin n => co_val j ι l1 l2 (fun i => O i c) (cmp c)
  refine ⟨s1, s2, hlin, fun f => ⟨fun h => hN f fun i => (hk' i f).2 fun z => (ι i).injective ?_, fun h => ?_⟩,
    ⟨M, _, _, inferInstance, _, inferInstance, (ι 0).comp j0, hF, hg⟩, P, fun c f => ⟨fun h => cap c f fun i => (hO1 i c f).1 fun z => ?_,
      fun h w => ?_⟩, fun O' => ?_⟩
  · change ι i _ = ι i z
    rw [← l3, show al (f : E) = 1 from h]
    rfl
  · rw [Subgroup.mem_bot.1 h, map_one]
  · rw [← hP, ← hP, h]
    exact iff_of_eq (congrArg (· ∈ (P c).1) (l3 i f z))
  · obtain ⟨i, z, rfl⟩ := l2 w
    rw [show (al.comp π.ker.subtype) f (ι i z) = ι i (ac i f z) from l3 i f z, hP, hP]
    exact (hO1 i c f).2 (sup_le_sup_left (bot_le (a := N i)) _ h) z
  obtain ⟨-, o2, o3⟩ := hO _ M π.ker L _ _ hlin hF
  obtain ⟨V, hV⟩ := o2 O'
  let R : ∀ i : ℕ, Place (Qb p) (KK i) := fun i => ⟨O'.1.comap (ι i : KK i →+* L), fun s => by
    change ι i _ ∈ O'.1
    rw [AlgHom.commutes]
    exact O'.2.1 s, fun h => V.2.2 (eq_top_iff.2 fun m _ => by
      obtain ⟨w, hw⟩ := up i (j0 m)
      have h1 : w ∈ O'.1.comap (ι i : KK i →+* L) := h ▸ ValuationSubring.mem_top _
      rw [← hV]
      change ι 0 (j0 m) ∈ O'.1
      rw [← hw]
      exact h1)⟩
  by_cases hx : ∃ (i : ℕ) (c : Fin n) (f : π.ker), MapsPlaceTo ((ac i).comp π.ker.subtype) f (O i c) (R i)
  · obtain ⟨i, c, f, hf⟩ := hx
    refine Or.inl ⟨c, (o3 (P c) O').1 (ValuationSubring.ext _ _ fun m => ?_)⟩
    obtain ⟨w, hw⟩ := up i (j0 m)
    have h1 : ι i (ac i f w) = ι i w := by
      rw [← l3, hw]
      exact (hF _).2 ⟨m, rfl⟩ f
    change ι 0 (j0 m) ∈ (P c).1 ↔ ι 0 (j0 m) ∈ O'.1
    rw [← hw, hP, hf w, ← h1]
    rfl
  · refine Or.inr fun f hf => Subgroup.mem_bot.2 (hN f fun i => ?_)
    refine (hO2 i (R i)).resolve_left (fun ⟨c, f, h⟩ => hx ⟨i, c, f, h⟩) f fun z => (hf (ι i z)).trans ?_
    exact iff_of_eq (congrArg (· ∈ O'.1) (l3 i f z))

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerColimit
