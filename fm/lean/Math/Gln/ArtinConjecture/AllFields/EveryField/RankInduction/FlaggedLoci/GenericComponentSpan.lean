import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.TangentVectors
import Gln.ArtinConjecture.AllFields.GaloisPoints.TangentDimension.BorelFiltration
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.LocalAbelianLifts
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.TatePairingLocalDuality
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.FlaggedLoci
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : Fld E} {n : ℕ} {𝔠 : Cond F}
  {R B G : Type} [CommRing R] [CommRing B] [Group G]

def commutatorEntry (x y : Mat n R) (i k : Fin (n + 1)) : R := (x i i - x k k) * y i k - x i k * (y i i - y k k)

theorem span_field {K : Type} [Field K] (ρ : G →* Mat n K) {u} (t : ∀ g, ρ g ∈ tri n K u) (δ : Fin (n + 1) → G →* K) (hδ : ∀ g i, ρ g i i = δ i g)
    (H : ∀ i k, Out u k i → ∃ g h, commutatorEntry (ρ g) (ρ h) i k ≠ 0) : Submodule.span K (Set.range ρ) = tri n K u := by
  refine Count.eq_tri _ (Submodule.span_le.2 (Set.range_subset_iff.2 t)) (Submodule.mul_le.1 ?_) (fun c => ?_) fun i l e => ?_
  · rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨g', rfl⟩, rfl⟩
    exact ⟨g * g', map_mul ..⟩
  · have ne (i k) (e : δ i = δ k) : ¬ Out u k i := fun o => by simpa [commutatorEntry, hδ, e] using H i k o
    simp only [Count.out_iff, not_lt] at ne
    have li := (linearIndependent_monoidHom G K).comp δ fun i k e => (Count.pos_inj u).1 ((ne k i e.symm).antisymm (ne i k e))
    change c ∈ Submodule.map (Matrix.diagLinearMap _ K K) (Submodule.span _ _)
    refine Submodule.span_le.2 ?_ ((span_flip_eq_top_iff_linearIndependent.2 li).ge trivial)
    rintro _ ⟨g, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨g, rfl⟩, funext (hδ g)⟩
  · obtain ⟨g, h, q⟩ := H i l (Count.out_iff.2 (by omega))
    exact ⟨_, Submodule.subset_span ⟨g, rfl⟩, _, Submodule.subset_span ⟨h, rfl⟩, by rwa [Count.comm_next (t g) (t h) e]⟩

omit [Group G] in
theorem spansAt_of_field (𝔭 : Ideal R) [q : 𝔭.IsPrime] (y : G → Mat n R) {u}
    (H : Submodule.span 𝔭.ResidueField (Set.range fun g => (y g).map (algebraMap R 𝔭.ResidueField)) = tri n _ u) : SpansAt y (tri n R u) 𝔭 := by
  have sum (x : Mat n R) : x = ∑ i, ∑ k, x i k • Matrix.single i k 1 := by simpa using Matrix.matrix_eq_sum_single x
  have clear (x) (m : x ∈ tri n 𝔭.ResidueField u) : ∃ s ∉ 𝔭, ∃ z ∈ Submodule.span R (Set.range y), ∀ i k, algebraMap R _ (z i k) = algebraMap R _ s * x i k := by
    rw [← H] at m
    induction m using Submodule.span_induction with
    | mem x h => obtain ⟨g, rfl⟩ := h; exact ⟨1, q.one_notMem, y g, Submodule.subset_span ⟨g, rfl⟩, by simp⟩
    | zero => exact ⟨1, q.one_notMem, 0, zero_mem _, by simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨s, hs, z, m, e⟩ := a
      obtain ⟨s', hs', z', m', e'⟩ := b
      exact ⟨s * s', q.mul_notMem hs hs', s' • z + s • z', add_mem (Submodule.smul_mem _ _ m) (Submodule.smul_mem _ _ m'),
        fun i k => by simp [e, e']; ring⟩
    | smul c _ _ a =>
      obtain ⟨s, hs, z, m, e⟩ := a
      obtain ⟨⟨⟨a⟩, ⟨b⟩, hb⟩, (h : c * algebraMap R _ b = algebraMap R _ a)⟩ := IsLocalization.surj (nonZeroDivisors (R ⧸ 𝔭)) c
      exact ⟨s * b, q.mul_notMem hs (mt eq_zero_iff_mem.2 (nonZeroDivisors.ne_zero hb)), a • z, Submodule.smul_mem _ _ m,
        fun i k => by simp [e, ← h]; ring⟩
  have one (a : Fin (n + 1) × Fin (n + 1)) : ∃ s ∉ 𝔭, ¬ Out u a.1 a.2 → s • Matrix.single a.1 a.2 1 ∈ Submodule.span R (Set.range y) ⊔ 𝔭 • ⊤ := by
    by_cases o : Out u a.1 a.2
    · exact ⟨1, q.one_notMem, absurd o⟩
    obtain ⟨s, hs, z, m, e⟩ := clear (Matrix.single a.1 a.2 1) fun i k h => if_neg (by rintro ⟨rfl, rfl⟩; exact o h)
    refine ⟨s, hs, fun _ => Submodule.mem_sup.2 ⟨z, m, _, ?_, add_sub_cancel ..⟩⟩
    rw [sum (_ - z)]
    refine sum_mem fun i _ => sum_mem fun k _ => Submodule.smul_mem_smul ?_ trivial
    rw [← Ideal.algebraMap_residueField_eq_zero, Matrix.sub_apply, map_sub, e]
    simp [Matrix.single_apply, apply_ite (algebraMap R 𝔭.ResidueField)]
  choose s hs h using one
  refine ⟨∏ a, s a, 𝔭.primeCompl.prod_mem fun a _ => hs a, fun x m => ?_⟩
  rw [sum x]
  simp only [Finset.smul_sum]
  refine sum_mem fun i _ => sum_mem fun k _ => ?_
  by_cases o : Out u i k
  · simp [m i k o]
  rw [smul_comm, Fintype.prod_eq_prod_compl_mul (i, k), mul_smul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (h (i, k) o))

def toD (v : F.Prime) : Dec v →ₜ* ↥(v.place.D ⊓ F.G) :=
  ⟨.mk' (fun g => ⟨g.1, g.2, g.1.2⟩) fun _ _ => rfl, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

theorem exists_unram (v : F.Prime) : ∃ ν : Dec v →ₜ* Multiplicative ℤ_[p], (∀ g : Dec v, g.1.1 ∈ v.place.I → ν g = 1) ∧ ν ⟨frob v, frob_mem v⟩ = .ofAdd 1 :=
  let ⟨f, a, b⟩ := Cheb.exists_unramChar F.K v.place
  ⟨f.comp (toD v), fun _ h => a _ h, b _ (isFrob_frob v)⟩

theorem exists_cocycle [IsCNL B] [IsDomain B] (hp : (p : B) ∈ maximalIdeal B) {v : F.Prime} (hv : Wild v) (pos : 0 < v.place.locDeg F.G)
    (α β : Dec v →* B) (ca : IsCont B α) (cb : IsCont B β) (g₀ : Dec v) :
    ∃ z : Dec v → B, IsCont B z ∧ (∀ g h, z (g * h) = α g * z h + z g * β h) ∧ z g₀ = 0 ∧ ∃ g, z g ≠ 0 := by
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra B K), IsFractionRing B K := ⟨FractionRing B, inferInstance, inferInstance, inferInstance⟩
  have inj := IsFractionRing.injective B K
  obtain ⟨e, ec, e1, e2⟩ : ∃ e : Tate.Loc F.G v.place →* Dec v, Continuous e ∧ (∀ g, e (toD v g) = g) ∧ ∀ g, toD v (e g) = g :=
    ⟨.mk' (fun g => ⟨⟨g, g.2.2⟩, g.2.1⟩) fun _ _ => rfl, (continuous_subtype_val.subtype_mk _).subtype_mk _, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : Dec v →* Kˣ, ∀ g, χ g = algebraMap B K (α g * β g⁻¹) :=
    ⟨(Units.map (algebraMap B K).toMonoidHom).comp (α.toHomUnits * β.toHomUnits⁻¹), fun _ => rfl⟩
  let r := MatRep.ofChar (χ.comp e)
  have t : Tate.IsTate B r (r.tate B) := ⟨hp, .ofChar ((((ca.mul (cb.comp continuous_inv)).algebraMap K).comp ec).congr fun _ => (hχ _).symm), rfl⟩
  obtain ⟨fd, d⟩ := t.finrank_contCocycles
  rw [Dual.pDeg, if_pos (show v.place ∈ pPlaces p from hv), Fintype.card_unit] at d
  let ev : contCocycles B r.lin ∅ →ₗ[K] K := ⟨⟨fun h => h.1 (toD v g₀) (), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨h, (h0 : h.1 (toD v g₀) () = 0), ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := ev) (by
    rw [d, Module.finrank_self]; change _ < _ + (1 + v.place.locDeg F.G) * 1; omega))
  have c : IsCont B fun g => h.1 (toD v g) () := (h.2.cont.apply ()).comp (toD v).continuous
  obtain ⟨N, fg, m, -⟩ := id c
  obtain ⟨a, a0, H⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors B) fg
  choose z hz using fun g => H _ (m g)
  have mul (g g') : z (g * g') = z g + α g * β g⁻¹ * z g' := inj (by
    simp [hz, h.2.mul, Matrix.mulVec, dotProduct, r, e1, hχ])
  refine ⟨fun g => z g * β g, .mul (.of_injective (Algebra.linearMap B K) inj ((c.const_smul a).congr fun g => (hz g).symm)) cb, fun g g' => ?_,
    mul_eq_zero_of_left (inj (by simp [hz, h0])) _, ?_⟩
  · have : β g⁻¹ * β g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    simp only [mul, map_mul]; linear_combination α g * z g' * β g' * this
  · contrapose! ne
    ext g ⟨⟩
    simpa [((Group.isUnit _).map β).mul_left_eq_zero.1 (ne (e g)), e2, nonZeroDivisors.ne_zero a0] using (hz (e g)).symm

theorem exists_commutatorEntry_notMem_sat (h : 𝔠.Valid n) (f1 : F.F1) (pos : ∀ v : WildPrime F, 0 < v.1.place.locDeg F.G) {v} (c : 𝔠.cut v = ∅) (t : v ∉ 𝔠.tie)
    {i k : Fin (n + 1)} (o : Out (up v.1) k i) :
    ∃ g g', commutatorEntry ((uL O F n).c v g).y ((uL O F n).c v g').y i k ∉ sat (𝔠.loc O n) (𝔠.diag.loc O n) := by
  classical
  have q := h.prime_diag (O := O) f1
  have ne : i ≠ k := by rintro rfl; simp [Out] at o
  obtain ⟨B, _, _, _, _, f, _, ker⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsDomain B) (_ : IsCNL B) (f : 𝕃 O F n →ₐ[O] B),
      IsLocalHom f ∧ ∀ r, f r = 0 ↔ r ∈ 𝔠.diag.loc O n :=
    ⟨𝕃 O F n ⧸ 𝔠.diag.loc O n, _, _, inferInstance, (h.smooth_diag f1).isCompleteNoetherianLocal_quotient₄, mkₐ O _, local_mk _, fun _ => eq_zero_iff_mem⟩
  have l' : 𝔠.diag.loc O n ≤ RingHom.ker f := fun r => (ker r).2
  have l := loc_le.trans l'
  have off (v g) {i k : Fin (n + 1)} (e : i ≠ k) : f (((uL O F n).c v g).y i k) = 0 := eqn l' (.cut v g i k (across_univ (Fin.val_ne_of_ne e)))
  have dg (v g) : ((uL O F n).c v g).y.map f = .diagonal fun i => chr l v i g := by
    ext a b; by_cases e : a = b
    · simp [e, y_diag l, chr_apply]
    · simp [e, off v g e]
  have sep : f ((uL O F n).δ v ⟨frob v.1, frob_mem _⟩ i - (uL O F n).δ v ⟨frob v.1, frob_mem _⟩ k) ≠ 0 := fun e => by
    choose ν a b using exists_unram (F := F)
    obtain ⟨u, hu, H⟩ := Cond.Valid.exists_tan (𝔠 := 𝔠.diag) ⟨h.gap, h.tie⟩ f1 q le_rfl (h.avoids f1)
    obtain ⟨d, hd, -, x⟩ := H f l' 0 (fun w g m => if w = v ∧ m = i then algebraMap O B (padicIntHom p O (ν w.1 g).toAdd) else 0)
      ⟨fun _ _ => rfl, fun w g g' => by ext m; simp [ite_add_ite], fun w m => by
        have := (analyticLocalRing_of_isLocalHom f).loc
        split_ifs; exacts [(IsCont.padic IsScal.p_mem (padicIntHom p O) (continuous_toAdd.comp (ν w.1).continuous)).localHom (algebraMap O B), .const 0],
        fun w g m => by ext; simp [Pres.hom_tors _ m], fun w g m _ e => by simp [a _ g e],
        fun w m g j => by simp [show w ≠ v from fun e => t (e ▸ m)]⟩
    refine ((Group.isUnit ⟨frob v.1, frob_mem _⟩).map (chr l v i)).ne_zero ?_
    simpa [x, b, ne.symm, mt (ker u).1 hu, chr_apply] using hd.2 _ ((ker _).1 e)
  have hp : (p : B) ∈ maximalIdeal B := fun u => IsScal.p_mem (O := O) ((analyticLocalRing_of_isLocalHom f).loc.1 _ (by rwa [map_natCast]))
  choose z cont mul z0 g' z1 using fun w : WildPrime F => exists_cocycle hp w.2 (pos w) _ _ (chr_cont l w i) (chr_cont l w k) ⟨frob w.1, frob_mem _⟩
  obtain ⟨d, hd, -, e⟩ := exists_tan_y l (zero_mem _) (fun _ _ _ => rfl) (fun w g => .of fun a b => if w = v ∧ a = i ∧ b = k then z w g else 0)
    (fun w g h => by
      ext a b
      simp only [dg, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
      split_ifs with e
      · rw [e.2.1, e.2.2, mul]
      · simp)
    (fun w a b => by simp only [Matrix.of_apply]; split_ifs; exacts [cont w, .const 0])
    (fun w g a b e => by
      obtain ⟨rfl, rfl, rfl⟩ := (ite_ne_right_iff.1 e).1
      exact ⟨ne, by rw [Count.out_iff] at o ⊢; omega, c, t⟩)
  refine ⟨⟨frob v.1, frob_mem _⟩, g' v, fun m => ?_⟩
  obtain ⟨u, hu, m⟩ := (mem_sat q).1 m
  rw [map_sub] at sep
  simpa [commutatorEntry, hd.1, e, off v _ ne, z0, z1, y_diag l, sep, mt (ker u).1 hu] using hd.2 _ m

end ArtinAllFields.EF.RankInduction₂.FlaggedLoci
