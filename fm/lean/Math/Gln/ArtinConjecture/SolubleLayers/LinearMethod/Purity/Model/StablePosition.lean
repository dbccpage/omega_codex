import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Positions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.StablePosition.LocalGenerators
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod
variable {p N : ℕ} [Fact p.Prime] {B : Base p} {K L : LimitField p} {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] {c : Cocycle N B K C} [IsAlgClosed C] [B.Over L.toSubgroup] {ν : 𝔾 p → Cˣ} {β : BlockCharacters N B L C}

namespace StablePosition

theorem finite_above (L : LimitField p) : Finite {M : LimitField p // L ≤ M} :=
  .of_injective (fun M (q : 𝔾 p ⧸ L.toSubgroup) => q.out ∈ M.1) fun M M' e => Subtype.ext (OpenSubgroup.ext fun g => by
    obtain ⟨l, k⟩ := QuotientGroup.mk_out_eq_mul L.toSubgroup g
    have := iff_of_eq (congrFun e (g : 𝔾 p ⧸ L.toSubgroup))
    simpa only [k, mul_mem_cancel_right (M.2 l.2), mul_mem_cancel_right (M'.2 l.2)] using this)

theorem exists_galois (B : Base p) (L : LimitField p) :
    ∃ F : PField p, FiniteDimensional ℚ_[p] F ∧ F.fixingSubgroup.Normal ∧ ∀ g, ∀ u ∈ F.fixingSubgroup, B.dec g u ∈ L := by
  have := L.toSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨F, f, e⟩ := exists_field (U := L.toSubgroup.normalCore.comap B.dec₀.toMonoidHom)
    ((L.toSubgroup.normalCore.isOpen_of_isClosed_of_finiteIndex (L.toSubgroup.normalCore_isClosed L.isClosed)).preimage B.dec₀.continuous)
  exact ⟨F, f, by rw [e]; infer_instance, fun g u m => by have := e.le m g⁻¹; rwa [inv_inv] at this⟩

theorem proj_mem (E : Space c) (h : c.IsBlk ν β) {x : Row p N → E.V} (inv : Inv L.toSubgroup x) (z : ∀ r : Row p N, r.g ∉ B.E₀ → x r = 0) (v : B.PrimesAboveP L) (i s) :
    E.proj v.emb i (β v i) (E.σ s⁻¹ (x ⟨B.dec₀ s * v.emb, i⟩)) ∈ Submodule.span C (Set.range (α := Blk.H (β v i)) fun j => E.pos β x ⟨v, i, j⟩) := by
  by_cases m : B.dec₀ s * v.emb ∈ B.E₀
  swap; rw [z ⟨_, i⟩ m, map_zero, map_zero]; exact zero_mem _
  obtain ⟨⟨w, k, j⟩, l, hl, e⟩ := (mem_E₀_iff (B := B) L ⟨_, i⟩).1 m
  rw [← e, inv l hl]
  obtain rfl : k = i := congrArg Row.i e
  replace e : B.dec₀ (Blk.gal (rep w.K j)) * w.emb * l⁻¹ = B.dec₀ s * v.emb := congrArg Row.g e
  obtain rfl : w = v := by
    simpa using ((B.pr_eq_iff_exists_mul (L := L)).2 ⟨_, _, L.toSubgroup.inv_mem hl, e.symm⟩).trans (B.pr_eq_iff_exists_mul.2 ⟨s, 1, one_mem _, (mul_one _).symm⟩).symm
  have := E.proj_σ (h.fits w k) (s⁻¹ * Blk.gal (rep w.K j)) ((B.fixingSubgroup_fld L _).ge (show B.dec _ _ ∈ L.toSubgroup by
    rwa [B.dec_apply, map_mul, map_inv, mul_assoc, mul_assoc, mul_inv_eq_iff_eq_mul.1 e, mul_assoc, inv_mul_cancel_left, inv_mul_cancel_left]))
    (E.σ (Blk.gal (rep w.K j))⁻¹ (x (row ⟨w, k, j⟩)))
  rw [← Module.End.mul_apply (E.σ _), ← E.σ.map_mul, mul_inv_cancel_right] at this
  exact (Submodule.smul_mem_iff _ (Units.ne_zero _)).1 (Submodule.subset_span ⟨j, this.symm⟩)

theorem of_span {x y : Multivectors.Position β} (h : ∀ v i, LinearIndependent C (M := Blk.H (β v i)) (fun j => y ⟨v, i, j⟩) ∧
    ∀ j, y ⟨v, i, j⟩ ∈ Submodule.span C (Set.range (α := Blk.H (β v i)) fun j => x ⟨v, i, j⟩)) : ∃ a : Cˣ, ∀ z : Multivectors.Multi β, Multivectors.Alt z → z x = a * z y := by
  choose M e using fun v i j => (Submodule.mem_span_range_iff_exists_fun C).1 ((h v i).2 j)
  let f (v i) := Fintype.linearCombination (M := Blk.H (β v i)) C fun k => x ⟨v, i, k⟩
  obtain ⟨a, ha⟩ : IsUnit (∏ b : B.PrimesAboveP L × Fin N, (Matrix.of (M b.1 b.2)).det) := IsUnit.prod_univ_iff.2 fun b =>
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 (.of_comp (f b.1 b.2) (by
      have := (h b.1 b.2).1; simp only [← e] at this; exact this)))
  refine ⟨a⁻¹, fun z alt => ?_⟩
  have := Multivectors.ArtinFormalismRatio.alt_det (n := fun v : B.PrimesAboveP L => Multivectors.half v.K) (z.compLinearMap fun a => f a.1 a.2.1)
    (fun m v i j j' ne e => alt _ v i j j' ne (by dsimp only; rw [e])) fun b => M b.1 b.2
  simp only [MultilinearMap.compLinearMap_apply, f, Fintype.linearCombination_apply_single, one_smul] at this
  rw [Units.eq_inv_mul_iff_mul_eq, ha]
  exact this.symm.trans (congrArg z (funext fun a => e a.1 a.2.1 a.2.2))

theorem exists_rows {V : Type} [AddCommGroup V] (f : (Multivectors.Slot N fun v : B.PrimesAboveP L => v.K) → V) :
    ∃ x : Row p N → V, Inv L.toSubgroup x ∧ (∀ r : Row p N, r.g ∉ B.E₀ → x r = 0) ∧ ∀ a, x (row a) = f a := by
  classical
  refine ⟨fun r => ∑ a, if r ∈ orb L.toSubgroup (row a) then f a else 0, fun l hl r => Finset.sum_congr rfl fun a _ => if_congr ?_ rfl rfl,
    fun r n => Finset.sum_eq_zero fun a _ => if_neg fun m => n ((mem_E₀_iff L r).2 ⟨a, m⟩),
    fun a => (Fintype.sum_eq_single a fun b n => if_neg (mt row_inj n)).trans (if_pos ⟨1, one_mem _, one_smul _ _⟩)⟩
  exact ⟨fun ⟨k, m, e⟩ => ⟨l⁻¹ * k, mul_mem (inv_mem hl) m, by rw [mul_smul, e, inv_smul_smul]⟩, fun ⟨k, m, e⟩ => ⟨l * k, mul_mem hl m, by rw [mul_smul, e]⟩⟩

theorem mem_span (E : Space c) {M : LimitField p} [B.Over M.toSubgroup] (le : M ≤ L) {δ : BlockCharacters N B M C} (h : c.IsBlk ν δ) {x : Row p N → E.V}
    (inv : Inv L.toSubgroup x) (z : ∀ r : Row p N, r.g ∉ B.E₀ → x r = 0) (v : B.PrimesAboveP M) (w : B.PrimesAboveP L) (i) {s l} (hl : l ∈ L) (e : w.emb = B.dec₀ s * v.emb * l)
    (y : Fin (Multivectors.half w.K) → E.V) (hx : ∀ k, x (row ⟨w, i, k⟩) = E.σ (Blk.gal (rep w.K k)) (y k)) (b)
    (gen : ∀ P : Submodule C E.V, (∀ u ∈ w.K.fixingSubgroup, ∀ j, E.σ u (y j) ∈ P) → E.σ s (E.inc v.emb i (δ v i) b) ∈ P) :
    b ∈ Submodule.span C (Set.range (α := Blk.H (δ v i)) fun j => E.pos δ x ⟨v, i, j⟩) := by
  have pm := proj_mem E h (x := x) (fun g m => inv g (le m)) z v i
  generalize Submodule.span C (Set.range (α := Blk.H (δ v i)) fun j => E.pos δ x ⟨v, i, j⟩) = P at pm ⊢
  specialize gen (P.comap (E.proj v.emb i (δ v i) ∘ₗ E.σ s⁻¹))
  simp only [Submodule.mem_comap, LinearMap.comp_apply, Representation.inv_self_apply, E.proj_inc (h.fits v i)] at gen
  refine gen fun u m k => ?_
  replace hx : x ⟨B.dec₀ (Blk.gal (rep w.K k)) * w.emb, i⟩ = _ := hx k
  generalize Blk.gal (rep w.K k) = r at hx
  specialize pm (r * u⁻¹ * s)
  rw [show (⟨B.dec₀ (r * u⁻¹ * s) * v.emb, i⟩ : Row p N) = (l * B.dec w.emb u) • ⟨B.dec₀ r * w.emb, i⟩ by rw [B.dec_apply]; simp [e, mul_assoc],
    inv (l * B.dec w.emb u) (L.toSubgroup.mul_mem hl ((B.fixingSubgroup_fld L w.emb).le m)), hx] at pm
  simpa only [mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply, Representation.inv_self_apply] using pm

theorem conj_mem {M : LimitField p} (le : M ≤ L) (h : IsChar L.toSubgroup ν) {g g' s l u} (hl : l ∈ L) (e : g' = B.dec₀ s * g * l) (m : ∀ g, B.dec g u ∈ M) :
    s⁻¹ * u * s ∈ (B.fld M g).fixingSubgroup ∧ (ν ∘ B.dec g) (s⁻¹ * u * s) = (ν ∘ B.dec g') u :=
  ⟨(B.fixingSubgroup_fld M g).ge (show B.dec g _ ∈ M by
    rw [show B.dec g (s⁻¹ * u * s) = B.dec (B.dec₀ s * g) u by simp only [B.dec_apply]; simp [mul_assoc]]; exact m _),
    .trans (congrArg ν (by simp only [B.dec_apply]; simp [e, mul_assoc])) (h.conj hl (le (m g')))⟩

end StablePosition

theorem Space.exists_stable (E : Space c) (𝔏 : Multivectors.Locals p) (h : c.IsBlk ν β) (S : Set (Place p)) [Fact (IsLevel L.toSubgroup S)]
    (L' : LimitField p) (t : Bool) : ∀ᶠ χ₀ : Chars _ C in (Fam.edge B L S).near C, ∃ x, Inv L.toSubgroup x ∧ (∀ r : Row p N, r.g ∉ B.E₀ → x r = 0) ∧
      ∀ (M : LimitField p) [B.Over M.toSubgroup], L' ≤ M → M ≤ L → ∀ δ : BlockCharacters N B M C, c.IsBlk (ν * χ₀ ∘ cl L.toSubgroup S) δ →
        ∃ a : Cˣ, ∀ z : Multivectors.Multi δ, Multivectors.Alt z → z (E.pos δ x) = a * z (Multivectors.hPos (fun v : B.PrimesAboveP M => 𝔏.Bd v.K) t δ) := by
  obtain ⟨F, _, _, hF⟩ := StablePosition.exists_galois B (L ⊓ L')
  have le (g) : F.fixingSubgroup ≤ (B.fld L g).fixingSubgroup := fun u m => (B.fixingSubgroup_fld L g).ge (hF g u m).1
  have := StablePosition.hasQuad (le 1)
  have := StablePosition.finite_above L'
  have cc (a : Chars (Cl L.toSubgroup S) C) : StablePosition.IsContinuousCharacterOn₃ L.toSubgroup (ν * a ∘ cl L.toSubgroup S) :=
    (StablePosition.cc_iff.2 ⟨h.isChar, h.cont⟩).elim fun f e => ⟨f * a.comp (toCl _ S), fun u => congrArg₂ (· * a ·) (e u) (cl_coe u).symm⟩
  have run {M : LimitField p} (l : M ≤ L) (g) : StablePosition.Runs B (B.fld M g) g fun a : Chars (Cl L.toSubgroup S) C => (ν * a ∘ cl L.toSubgroup S) ∘ B.dec g :=
    ⟨fun u m => l ((B.fixingSubgroup_fld M g).le m), ν ∘ B.dec g, fun _ _ => rfl⟩
  have gens (w : B.PrimesAboveP L) (i) := (run le_rfl w.emb).gens E 𝔏 t (h.fits w i) (fun a => (cc a).elim fun f e => ⟨f.comp (B.loc L _), fun _ => e _⟩) (le _)
  choose s l hl e using fun g => (B.pr_eq_iff_exists_mul (L := L)).1 (B.pr L g).prime_of_embedding_eq.symm
  have mv (M : {M : LimitField p // L' ≤ M}) (_ : B.Over M.1.toSubgroup) (k : M.1 ≤ L) (v : B.PrimesAboveP M.1) (i) := ((run k v.emb).near c i (𝔏.Bd v.K).c).and
    ((run k v.emb).move F i E 𝔏 t (g' := (B.pr L v.emb).emb) (s := s v.emb)
      (by have := (B.pr L v.emb).emb_mem
          rwa [e, mul_mem_cancel_right (show _ ∈ B.E₀ from Base.Over.le_E₀ (L := L.toSubgroup) (hl _)), mul_mem_cancel_right v.emb_mem] at this)
      (by rw [e, mul_inv_rev, inv_mul_cancel_right]; exact inv_mem (h.le (hl _))))
  simp only [← Filter.eventually_all] at mv gens
  filter_upwards [gens, mv] with a gens mv
  choose η fit y gen using gens
  obtain ⟨x, inv, z, hx⟩ := StablePosition.exists_rows (B := B) (L := L) fun b => E.σ (Blk.gal (rep _ b.2.2)) (y b.1 b.2.1 b.2.2)
  refine ⟨x, inv, z, fun M o l1 l2 δ hδ => StablePosition.of_span fun v i => ?_⟩
  obtain ⟨near, mv⟩ := mv ⟨M, l1⟩ o l2 v i
  dsimp only [Multivectors.hPos] at near mv ⊢
  have ind := StablePosition.indep 𝔏 t (near (δ v i) (hδ.fits v i))
  use ind
  intro j
  replace mv := mv (δ v i) _ _ (hδ.fits v i) (fit (B.pr L v.emb) i) fun u m => StablePosition.conj_mem l2 (StablePosition.cc_iff.1 (cc a)).1 (hl v.emb) (e v.emb) fun g => l1 (hF g u m).2
  specialize mv (Submodule.subset_span (Set.mem_range_self j))
  apply StablePosition.mem_span E l2 hδ inv z v (B.pr L v.emb) i (hl v.emb) (e v.emb) (y (B.pr L v.emb) i) fun k => hx ⟨B.pr L v.emb, i, k⟩
  exact fun P m => gen (B.pr L v.emb) i P m (Submodule.mem_comap.1 mv)

end ArtinSoluble.L.Purity₂.Mod
