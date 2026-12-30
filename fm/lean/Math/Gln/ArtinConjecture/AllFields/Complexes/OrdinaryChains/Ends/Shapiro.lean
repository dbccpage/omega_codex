import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.PartitionsOfUnity
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.Blocks
noncomputable section
open scoped Classical Pointwise TensorProduct
open Matrix Function Topology Filter
namespace ArtinAllFields.Cx
open Ch Lc Blk
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {X : Side p K} {S : Set (Pl K)}
  {b : Bool} {π : Submodule R (GA K n → W)} {χ : (Af K)ˣ →* Rˣ} {𝓘 : Types}

namespace End

theorem injective_map {Γ Γ' I : Type} [Group Γ] [Group Γ'] {Φ : Sys R Γ I W} {Ψ : Sys R Γ' I W} {q} (m : Φ.IsMap Ψ q id id) (v : Φ.Valid) (w : Ψ.Valid)
    (null : Ψ.null ≤ Φ.null) (orb : ∀ s γ, s ≠ [] → Φ.sub s ≠ ⊥ → Φ.sub (s.map (Ψ.act γ)) ≠ ⊥ → ∃ δ, Φ.act δ = Ψ.act γ) : Injective (Φ.map Ψ id id) := by
  obtain ⟨T, nil, rep⟩ := v.exists_reps
  obtain ⟨E, hE⟩ := v.exists_equiv T nil rep
  refine (injective_iff_map_eq_zero _).2 (E.surjective.forall.2 fun x z => ?_)
  choose a ha using fun s => Submodule.Quotient.mk_surjective _ (x s)
  have ne (s : T) : s.1 ≠ [] := ne_of_mem_of_not_mem s.2 nil
  have nz (s) (h : s ∈ x.support) : Φ.sub s ≠ ⊥ := fun e => DFinsupp.mem_support_iff.1 h (by rw [← ha, show a s = 0 from Subtype.ext (e.le (a s).2)]; rfl)
  rw [← DirectSum.sum_support_of x] at z ⊢
  simp only [map_sum, ← ha, hE, m.map_of (a _).2, List.map_id, id] at z ⊢
  refine Finset.sum_eq_zero fun s hs => Sys.of_null (null _ (w.null_of_sum z hs (ne s) (by simpa using m.sub _ (ne s) _ (a s).2) fun t ht γ e => ?_))
  obtain ⟨δ, hδ⟩ := orb t γ (ne t) (nz t ht) (e ▸ nz s hs)
  rw [← hδ] at e
  obtain rfl : δ = 1 := (rep t (ne t)).unique (e ▸ s.2) (by rw [v.list_one]; exact t.2)
  exact Subtype.ext ((v.list_one _).symm.trans e)

theorem exists_move {F F' : CoordSubspace K n} (e : Module.finrank K F = Module.finrank K F') : ∃ γ, CoordSubspace.move γ F = F' := by
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (LinearEquiv.ofFinrankEq _ _ e)
  obtain ⟨γ, h⟩ : IsUnit (LinearMap.toMatrix' g.toLinearMap) := LinearMap.isUnit_toMatrix'_iff.2 ((Module.End.isUnit_iff _).2 g.bijective)
  refine ⟨γ, (congrArg F.map (show γ.val.mulVecLin = g.toLinearMap from h ▸ Matrix.toLin'_toMatrix' _)).trans ?_⟩
  refine Submodule.eq_of_le_of_finrank_eq ?_ ((g.finrank_map_eq F).trans e)
  rintro _ ⟨x, hx, rfl⟩
  exact Set.mem_of_eq_of_mem (hg ⟨x, hx⟩).symm (Subtype.prop _)

theorem eq_of_shares {s : List (SubspaceFlagVertex K n)} (ne : s ≠ []) {F F'} (h : Shares s F) (h' : Shares s F') (e : Module.finrank K F = Module.finrank K F') : F = F' :=
  let ⟨x, m⟩ := List.exists_mem_of_ne_nil _ ne
  (x.chain.total (h x m) (h' x m)).elim (Submodule.eq_of_le_of_finrank_eq · e) fun l => (Submodule.eq_of_le_of_finrank_eq l e.symm).symm

theorem shares_move {s : List (SubspaceFlagVertex K n)} {F} (h : Shares s F) (γ : GeneralLinearOver K n) : Shares (s.map (γ • ·)) (CoordSubspace.move γ F) :=
  List.forall_mem_map.2 fun v m => ⟨F, h v m, rfl⟩

theorem isStd_cell (lev : IsLev p S) {w} (hw : w ∈ supportedOnPlaces (Fin n) (X.cellPlaces S b)) (m) : IsStd S (X.pos (endSub n K b) (X.cell b w m)) (endType n b) :=
  (X.isStd_iff_cell lev b _).2 ⟨w, hw, m, 0, 1, one_mem _, by simp⟩

variable [Algebra ℤ_[p] R]

theorem parSys_sub {s} (h : Shares s (endSub n K b)) : (X.parSys S b π χ 𝓘).sub s =
    coef S (cong p K _) (X.ind S π χ) ⊓ vanish R W {a | X.Allows (X.allow S (step n 𝓘 ∅)) (endSub n K b) a} := if_pos h

theorem parSys_bot {s} (h : ¬ Shares s (endSub n K b)) : (X.parSys S b π χ 𝓘).sub s = ⊥ := if_neg h

theorem parSys_cases {s f} (m : f ∈ (X.parSys S b π χ 𝓘).sub s) : f = 0 ∨ Shares s (endSub n K b) :=
  or_iff_not_imp_right.2 fun h => by rwa [parSys_bot h] at m

theorem valid_par : (X.parSys S b π χ 𝓘).Valid := by
  have v := (X.valid_sys : (X.high S π χ 𝓘 {b}).Valid).res (par (endSub n K b)).subtype Subtype.val_injective
  refine ⟨v.act_one, v.act_mul, v.free, v.lin, v.ρ_one, v.ρ_mul, fun t s _ le f m => ?_, v.null_anti, fun γ s f m => ?_, v.null_act⟩ <;>
    obtain rfl | sh := parSys_cases m
  · exact zero_mem _
  · rwa [parSys_sub fun x hx => sh x (le hx), ← parSys_sub sh]
  · exact Submodule.zero_mem _
  · have e : CoordSubspace.move γ.1 (endSub n K b) = endSub n K b := γ.2
    rw [parSys_sub sh] at m
    have sh' := shares_move sh γ.1
    rw [e] at sh'
    rw [parSys_sub (by exact sh')]
    refine ⟨v.sub_act γ s f m.1, fun a ha => m.2 _ ?_⟩
    rwa [Set.mem_setOf_eq, Side.Allows, ← X.pos_move γ.1, e, mul_inv_cancel_left]
end End

open End in
theorem Side.IsStep.shapiro [Algebra ℤ_[p] R] (h : X.IsStep S π χ 𝓘) (b) : (X.parSys S b π χ 𝓘).Valid ∧
    (X.parSys S b π χ 𝓘).IsMap (X.ends S π χ 𝓘 {b}) Subtype.val id id ∧ Bijective ((X.parSys S b π χ 𝓘).map (X.ends S π χ 𝓘 {b}) id id) := by
  have w : (X.ends S π χ 𝓘 {b}).Valid := X.valid_rel
  have le (s) : (X.parSys S b π χ 𝓘).sub s ≤ (X.ends S π χ 𝓘 {b}).sub s := fun f m => by
    obtain rfl | sh := parSys_cases m
    · exact zero_mem _
    · rw [parSys_sub sh] at m; exact ⟨m.1, fun a ha => m.2 a (ha _ sh)⟩
  have m : (X.parSys S b π χ 𝓘).IsMap (X.ends S π χ 𝓘 {b}) Subtype.val id id := ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ _ _ _ => rfl, fun s _ f m => by rw [List.map_id]; exact le s m, fun s _ f _ m => by rw [List.map_id]; exact m⟩
  refine ⟨valid_par, m, injective_map m valid_par w le_rfl fun s γ ne a c => ?_, fun x => LinearMap.mem_range.1 ?_⟩
  · exact ⟨⟨γ, eq_of_shares (by simpa using ne) (shares_move (not_imp_comm.1 parSys_bot a) γ) (not_imp_comm.1 parSys_bot c)
      (Submodule.equivMapOfInjective γ.val.mulVecLin (mulVec_injective_of_isUnit γ.isUnit) _).finrank_eq.symm⟩, rfl⟩
  have std {s f a} (hf : f ∈ (X.ends S π χ 𝓘 {b}).sub s) (ha : a ∈ X.alive (X.allow S (step n 𝓘 {b})) s) (ne : f a ≠ 0) :
      ∃ F, Shares s F ∧ Module.finrank K F = Module.finrank K (endSub n K b) ∧ ¬ X.Allows (X.allow S (step n 𝓘 ∅)) F a := by
    obtain ⟨_, rfl, -, F, sh, st⟩ := h.exists_std ha fun k => ne (hf.2 a k)
    exact ⟨F, sh, (h.finrank_of_std st).trans (h.finrank_of_std (isStd_cell h.lev (zero_mem _) 1)).symm, h.not_allows st⟩
  have key {s f} (ne : s ≠ []) (hf : f ∈ (X.ends S π χ 𝓘 {b}).sub s) (sh : Shares s (endSub n K b)) :
      Sys.of _ s f ∈ LinearMap.range ((X.parSys S b π χ 𝓘).map (X.ends S π χ 𝓘 {b}) id id) := by
    obtain ⟨f', c, z, e⟩ := h.exists_cut ∅ {b} (· = endSub n K b) (Shares s) hf.1 fun a k ha => not_not.1 fun nz =>
      let ⟨F, sh', e, no⟩ := std hf ha nz
      no (k F (eq_of_shares ne sh' sh e))
    have : f' ∈ (X.parSys S b π χ 𝓘).sub s := by rw [parSys_sub sh]; exact ⟨c, fun a ha => z a (forall_eq.2 ha)⟩
    refine ⟨_, (m.map_of this).trans ?_⟩
    rw [List.map_id]; exact of_congr (le s this) hf fun a ha => sub_eq_zero.2 (e a ha)
  refine Sys.Ch.ind' (zero_mem _) (fun s ne f hf => ?_) (fun _ _ => add_mem) x
  by_cases z : f ∈ (X.ends S π χ 𝓘 {b}).null s
  · rw [Sys.of_null z]; exact zero_mem _
  obtain ⟨a, ha, nz⟩ := not_forall₂.1 z
  obtain ⟨F, sh, e, -⟩ := std hf ha nz
  obtain ⟨γ, e⟩ := exists_move e
  rw [← w.of_act γ hf]
  exact key (by simpa using ne) (w.sub_act γ s f hf) (e ▸ shares_move sh γ)

end ArtinAllFields.Cx
