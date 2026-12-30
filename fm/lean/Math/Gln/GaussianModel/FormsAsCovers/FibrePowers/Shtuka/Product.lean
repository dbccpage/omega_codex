import Gln.GaussianModel.FormsAsCovers.FibrePowers.Shtuka.GenericFibrePoint

noncomputable section
namespace FormsAsCovers.Powers.Shtuka.Base
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hulls Grand Grand.Count Grand.Far Filter Topology Real 𝔸
open Grand.Volume (Exact)

variable {L : Lin} [World L] [Arith L] {ι : Type} [Finite ι] {n : ℕ} [HasField n] {B B' : Base}

namespace Hom
variable (h : B'.Hom B)

protected def id (B : Base) : B.Hom B := ⟨id, tendsto_id, by simp⟩

def comp {C : Base} (g : C.Hom B') : C.Hom B := ⟨_, h.tendsto.comp g.tendsto, ((g.tendsto.eventually h.same).and g.same).mono fun _ e => e.1.trans e.2⟩

variable (L) in
def emb : SitedFieldEmbedding (B.Field L) (B'.Field L) := FieldUltraproduct.reindex (fun _ => (Kbar L).lin) h.tendsto

@[simp] theorem emb_ultralimit₂ (X : ℕ → (Kbar L).lin.Sub ι) : h.emb L (ulim _ X) = ulim _ fun i => X (h.toFun i) := FieldUltraproduct.reindex_ultralimit ..

theorem consts (C : (B'.Field L).Sub ι) : B'.consts L C → ∃ C₀, B.consts L C₀ ∧ h.emb L C₀ = C := by
  rintro ⟨C, -, rfl⟩; exact ⟨_, ⟨C, trivial, rfl⟩, FieldUltraproduct.reindex_ultrapowerDiagonal ..⟩

theorem base (C : (B'.Field L).Sub ι) (m : B'.base L C) : ∃ C₀, B.base L C₀ ∧ h.emb L C₀ = C := by
  obtain ⟨Z, rfl⟩ := B'.base_iff.1 m
  exact ⟨_, B.base_iff.2 ⟨Z, rfl⟩, (h.emb_ultralimit₂ _).trans (ultralimit_congr₄ (h.same.mono fun _ => congrArg Z))⟩

def pull (x : B.Point L n) : B'.Point L n := ⟨x.pt ∘ h.toFun, x.tendsto.comp h.tendsto, (x.density.comp h.tendsto).congr' (h.same.mono fun _ e => by simp [e])⟩

theorem emb_pull (x : B.Point L n) (X) : sysMap (h.pull x).emb X = sysMap (h.emb L) (sysMap x.emb X) := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  simp only [sysMap_sys, Point.emb_eq, emb_ultralimit₂]; rfl

variable (L) in
include h in
theorem exists_product : ∃ (C : Base) (p : C.Hom B') (q : C.Hom B), ∀ X x, above (B.base L) X x ≤ above (p.emb L).range (sysMap (q.emb L) X) x := by
  obtain ⟨𝒱, sec⟩ := exists_sections B'.𝒰 B'.ξ
  replace sec S (m : S ∈ B'.𝒰) : ∀ᶠ ω : ℝ → ℕ in 𝒱, ∀ᶠ i in B.𝒰, ω (B.ξ i) ∈ S ∧ B'.ξ (ω (B.ξ i)) = B.ξ i := (sec S m).mono fun ω m =>
    Ultrafilter.frequently_iff_eventually.1 (h.tendsto.frequently ((m.and h.same).mono fun _ e => by rw [e.2]; exact e.1).frequently)
  obtain ⟨𝒲, iff⟩ : ∃ 𝒲 : Ultrafilter ℕ, ∀ P : ℕ → ℕ → Prop, (∀ᶠ m : ℕ in 𝒲, P m.unpair.1 m.unpair.2) ↔ ∀ᶠ ω : ℝ → ℕ in 𝒱, ∀ᶠ i in B.𝒰, P (ω (B.ξ i)) i :=
    ⟨(uiter 𝒱 fun _ => B.𝒰).map fun p => (p.1 (B.ξ p.2)).pair p.2, by simp⟩
  have t : Tendsto (·.unpair.2 : ℕ → ℕ) 𝒲 B.𝒰 := fun S m => (iff fun _ i => i ∈ S).2 (.of_forall fun _ => m)
  refine ⟨⟨𝒲, (B.ξ ·.unpair.2), B.tendsto.comp t⟩, ⟨(·.unpair.1), fun S m => (iff fun i _ => i ∈ S).2 ((sec S m).mono fun _ h => h.mono fun _ => And.left),
    (iff (B'.ξ · = B.ξ ·)).2 ((sec _ univ_mem).mono fun _ h => h.mono fun _ => And.right)⟩, ⟨_, t, .of_forall fun _ => rfl⟩, fun X x => ?_⟩
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  simp only [above, sysMap_sys, Sys.hull_sys, Emb.excess_hom_eq]
  have := exc_nonneg N A
  gcongr ?_ / _ / _
  refine @le_ciInf _ _ _ ⟨⟨⊤, Class.top _⟩⟩ _ _ fun C => le_of_forall_gt_imp_ge_of_dense fun c lt => ?_
  obtain ⟨Z, e⟩ := (SitedFieldEmbedding.range_apply _).1 C.2
  obtain ⟨⟨Z, _, rfl⟩, ⟨N, _, rfl⟩, A, _, rfl⟩ := And.intro (exists_ultralimit_eq Z) (And.intro (exists_ultralimit_eq N) (exists_ultralimit_eq A))
  simp only [← e, emb_ultralimit₂] at lt
  obtain ⟨ω, le⟩ := ((iff fun j i => exc (N i) (Z j) + exp x * exc (Z j) (A i) ≤ c).1
    (((tendsto_exc_ultralimit 𝒲 _ _).add ((tendsto_exc_ultralimit 𝒲 _ _).const_mul _)).eventually_le_const lt)).exists
  exact (rawHull_le (exp_nonneg x) (B.base_iff.2 ⟨(Z <| ω ·), rfl⟩)).trans (le_of_tendsto ((tendsto_exc_ultralimit B.𝒰 _ _).add ((tendsto_exc_ultralimit B.𝒰 _ _).const_mul _)) le)

end Hom

variable (L n B) in
theorem exists_plain_point [NeZero n] : ∃ (C : Base) (_ : C.Hom B) (x : C.Point L n), ∀ᶠ m in C.𝒰, IsPlain (x.pt m) := by
  have : Countable (NumberField.RingOfIntegers (Fld n)) := Finsupp.Countable.of_moduleFinite (R := ℤ)
  have : Nonempty {α : Fin n → NumberField.RingOfIntegers (Fld n) // α ≠ 0} := ⟨1, one_ne_zero⟩
  obtain ⟨f, onto⟩ := exists_surjective_nat (ℕ × {α : Fin n → NumberField.RingOfIntegers (Fld n) // α ≠ 0})
  let pt (m) : FarPoint n := ⟨shrink n (exp (B.ξ (f m).1 / n)), intDir (f m).2.1⟩
  have pos := Nat.cast_pos (α := ℝ) |>.2 (NeZero.pos n)
  have : (comap (f · |>.1) B.𝒰 ⊓ comap pt (generic (matrices L) n)).NeBot := inf_neBot_iff.2 fun S ⟨T, m, l⟩ S' ⟨G, g, l'⟩ => by
    obtain ⟨i, most, b⟩ := (((tendsto_shrink_stableRecedingFilter.comp (tendsto_exp_atTop.comp (B.tendsto.atTop_div_const pos))).eventually (eventually_most _ g)).and m).exists
    obtain ⟨α, a, ne⟩ := Far.exists_int (most.and (directions_site_ne _ (one_ne_zero (α := Fin n → ℚ))))
    obtain ⟨j, e⟩ := onto (i, ⟨α, fun z => ne (by simp [z, FarPoint.site, intDir])⟩)
    exact ⟨j, l (by simpa only [Set.mem_preimage, e] using! b), l' (by simpa only [Set.mem_preimage, pt, e] using! a)⟩
  obtain ⟨𝒰, le⟩ := @exists_ultrafilter_le _ _ this
  have t := tendsto_comap.mono_left (le.trans inf_le_left)
  exact ⟨⟨𝒰, _, B.tendsto.comp t⟩, ⟨_, t, by simp⟩, ⟨pt, tendsto_comap.mono_left (le.trans inf_le_right), by simp [pt, density_shrink, exp_pos, mul_div_cancel₀ _ pos.ne']⟩,
    ((B.tendsto.comp t).eventually_ge_atTop 0).mono fun m z =>
      ⟨⟨_, Growth.shaped_shrink (one_le_exp (div_nonneg z pos.le)) (exp_pos _) le_rfl (le_mul_of_one_le_left (by positivity) one_le_two)⟩, _, (f m).2.2, rfl⟩⟩

variable (L n B) in
theorem exists_point [NeZero n] : ∃ (C : Base) (_ : C.Hom B), Nonempty (C.Point L n) := let ⟨C, h, x, _⟩ := exists_plain_point L n B; ⟨C, h, ⟨x⟩⟩

theorem Point.const (x : B.Point L n) {X : Lin.Sub _ ι} : Sht.consts _ n X → B.consts L (x.emb X) := by rintro ⟨C, -, rfl⟩; exact ⟨C, trivial, (x.emb_const C).symm⟩

theorem Point.consts (x : B.Point L n) (C : Lin.Sub _ ι) : B.consts L C → ∃ C₀, Sht.consts _ n C₀ ∧ x.emb C₀ = C := by
  rintro ⟨C, -, rfl⟩; exact ⟨_, ⟨C, trivial, rfl⟩, x.emb_const C⟩

theorem fast_mul {F Ω : Lin} [Tensor F] [Tensor Ω] [Complete F] [Complete Ω] {σ : SitedFieldEmbedding F Ω} {k₀ : SubField F} {k : SubField Ω} [Exact k]
    (h : ∀ {ι : Type} [Finite ι] (Z : Ω.Sub ι), k Z → ∃ Z₀, k₀ Z₀ ∧ σ Z₀ = Z) {X Y r e} (x : Fast k₀ X r) (y : Fast σ.range Y e)
    (ox : ∀ a, (sysMap σ (X a)).Over k ⊤) (oy : ∀ a, (Y a).Over k ⊤) : Fast k (fun a => sysMap σ (X a) * Y a) (r + e) := by
  have sub : k ≤ σ.range := fun _ _ Z m => (SitedFieldEmbedding.range_apply _).2 ((h Z m).imp fun _ => And.right)
  have : Exact σ.range := ⟨Exact.packings.mono sub, Exact.exchanges.mono sub le_rfl⟩
  refine (x.map h).mul (Exact.rich k) (Exact.rich _) sub (fun a => ?_) oy y
  obtain ⟨N, A, e⟩ := (X a).exists_rep
  have := ox a
  simp only [← e, sysMap_sys, Sys.over_sys] at this ⊢
  exact ⟨this.1, SitedFieldEmbedding.range_self .., this.2.2⟩

variable {I : Type} {n : I → ℕ} [∀ i, HasField (n i)]

theorem exists_copies {X : ∀ i, ℕ → Sys (Sht (matrices L) (n i))} {g : ℝ} {e : I → ℝ} (o : ∀ i a, (X i a).Over (Sht.consts _ _) ⊤) (total : ∀ i, Fast (Sht.consts _ _) (X i) (g + e i))
    (fibre : ∀ i B, ∃ (C : Base) (_ : C.Hom B) (x : C.Point L (n i)), (∀ᶠ m in C.𝒰, IsPlain (x.pt m)) ∧
      Fast (C.base L) (sysMap x.emb <| X i ·) (e i)) (B) {s : Finset I} (ne : s.Nonempty) :
    ∃ (C : Base) (_ : C.Hom B) (Y : I → ℕ → Sys (C.Field L)), (∀ i ∈ s, ∃ x : C.Point L (n i), (∀ᶠ m in C.𝒰, IsPlain (x.pt m)) ∧ ∀ a, Y i a = sysMap x.emb (X i a)) ∧
      Fast (C.consts L) (∏ i ∈ s, Y i ·) (g + ∑ i ∈ s, e i) ∧ Fast (C.base L) (∏ i ∈ s, Y i ·) (∑ i ∈ s, e i) := by
  classical
  induction ne using Finset.Nonempty.cons_induction with
  | singleton i =>
    obtain ⟨C, h, x, plain, f⟩ := fibre i B
    exact ⟨C, h, fun _ a => sysMap x.emb (X i a), by simpa using ⟨x, plain, fun _ => rfl⟩, by simpa using (total i).map x.consts, by simpa⟩
  | cons i s new _ ih =>
    obtain ⟨B₁, h₁, Y, pt, a, b⟩ := ih
    obtain ⟨B₂, h₂, x, plain, η, z, c, f⟩ := fibre i B₁
    obtain ⟨C, p, q, le⟩ := (Hom.id B₂).exists_product L
    have fast : Fast (p.emb L).range (sysMap (q.pull x).emb <| X i ·) (e i) := ⟨η, z, c, f.mono fun _ l => by simpa only [q.emb_pull] using l.trans (le ..)⟩
    have ov {j} (y : C.Point L (n j)) a := over_emb (σ := y.emb) y.const (o j a)
    replace pt j (m : j ∈ s) : ∃ y : C.Point L (n j), (∀ᶠ m in C.𝒰, IsPlain (y.pt m)) ∧ ∀ a, sysMap (p.emb L) (sysMap (h₂.emb L) (Y j a)) = sysMap y.emb (X j a) :=
      let ⟨y, plain, e⟩ := pt j m; ⟨p.pull (h₂.pull y), (h₂.comp p).tendsto.eventually plain, fun a => by rw [e, Hom.emb_pull, Hom.emb_pull]⟩
    have old a : (sysMap (p.emb L) (sysMap (h₂.emb L) (∏ j ∈ s, Y j a))).Over (C.consts L) ⊤ := by
      rw [map_prod, map_prod]; exact .prod fun j m => let ⟨y, _, e⟩ := pt j m; e a ▸ ov y a
    refine ⟨C, (h₁.comp h₂).comp p, fun j a => if j ∈ s then sysMap (p.emb L) (sysMap (h₂.emb L) (Y j a)) else sysMap (q.pull x).emb (X i a),
      (Finset.forall_mem_cons ..).2 ⟨⟨q.pull x, q.tendsto.eventually plain, fun _ => ite_eq_right new⟩, fun j m => (pt j m).imp fun _ => And.imp_right fun e a => (ite_eq_left m).trans (e a)⟩, ?_⟩
    simp only [Finset.prod_cons, Finset.sum_cons, ite_eq_right new, Finset.prod_ite_of_true fun _ (m : _ ∈ s) => m, mul_comm (sysMap (q.pull x).emb _), add_comm (e i), ← add_assoc, ← map_prod]
    exact ⟨fast_mul p.consts (a.map h₂.consts) fast old (ov _),
      fast_mul p.base (b.map h₂.base) fast (old · |>.mono C.consts_le le_rfl) (ov _ · |>.mono C.consts_le le_rfl)⟩

variable [Fintype I] [∀ i, NeZero (n i)]

def Independent (x : ∀ i, B.Point L (n i)) : Prop := ∃ V : ∀ i, Sys (Sht (matrices L) (n i)), (∀ i, Sht.IsTame (V i)) ∧ ∃ q > 1,
  letI X a := ∏ i, sysMap (x i).emb ((Sht.scaling _ _).run (V i) q a)
  Fast (B.consts L) X ((2 + ∑ i, (2 * frank (n i) - 2 : ℝ) - 1 / 2) * log q) ∧ Fast (B.base L) X ((∑ i, (2 * frank (n i) - 2 : ℝ) - 1 / 2) * log q)

theorem Independent.pull {x : ∀ i, B.Point L (n i)} (h : B'.Hom B) : Independent x → Independent fun i => h.pull (x i)
  | ⟨V, v, q, q1, a, b⟩ => ⟨V, v, q, q1, by simpa only [h.emb_pull, map_prod] using And.intro (a.map h.consts) (b.map h.base)⟩

theorem exists_plain [Nonempty I] (𝓖 : ∀ i, Setting L (n i)) (B : Base) :
    ∃ (C : Base) (_ : C.Hom B) (x : ∀ i, C.Point L (n i)), (∀ i, ∀ᶠ m in C.𝒰, IsPlain ((x i).pt m)) ∧ Independent x := by
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt (a := (1 / 4 : ℝ)) (by norm_num) (Fintype.card I)
  have := le_mul_of_one_le_left ε0.le (Nat.one_le_cast.2 (Fintype.card_pos (α := I)))
  obtain ⟨q, q1, h⟩ := ((eventually_gt_atTop 1).and (eventually_all.2 fun i => exists_run_ent (𝓖 i).isSharp (e := 2 * frank (n i) - ε) (by simpa))).exists
  choose V v h using h
  have ⟨e, lq⟩ := And.intro (exp_log (one_pos.trans q1)) (log_pos q1)
  have o i a := (Sht.scaling _ _).over_run (Sht.IsTame.over (v i)) q a
  obtain ⟨C, hom, Y, pt, a, b⟩ := exists_copies (g := 2 * log q) (e := fun i => (2 * frank (n i) - 2 - 2 * ε) * log q) o
    (fun i => (fast_of_ent (e' := 2 * frank (n i) - 2 * ε) _ (Sht.IsTame.over (v i)) q1 (by linarith [Nat.one_le_cast (α := ℝ) |>.2 (fieldRank_pos (n i))]) (by linarith) (h i)).mono (by linarith))
    (fun i B => by
      obtain neg | pos := le_total ((2 * frank (n i) - 2 - 2 * ε) * log q) 0
      · obtain ⟨C, hom, x, plain⟩ := exists_plain_point L (n i) B
        refine ⟨C, hom, x, plain, .mono neg ⟨1, one_pos, 0, .of_forall fun a => ?_⟩⟩
        simpa [above, Sys.hull_one] using above_le_mul (Exact.rich _) .one (over_emb (C.consts_le <| x.const ·) (o i a)) 0
      obtain ⟨A, ne, tame, eq⟩ := v i
      obtain ⟨Y, -, gives⟩ := tame.1
      simpa only [e, eq] using exists_fast_plain ne gives B (Sht.finiteOnLegs tame) (g := (2 * frank (n i) - ε) * log q) lq.le pos (by linarith [mul_pos ε0 lq])
        fun a => by rw [e, eq]; linarith [h i a]) B Finset.univ_nonempty
  choose x plain eq using fun i => pt i (Finset.mem_univ i)
  simp only [eq, ← Finset.sum_mul] at a b
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at a b
  refine ⟨C, hom, x, plain, V, v, q, q1, a.mono ?_, b.mono ?_⟩ <;> linarith only [mul_lt_mul_of_pos_right small lq]

theorem exists_independent [Nonempty I] (𝓖 : ∀ i, Setting L (n i)) (B : Base) : ∃ (C : Base) (_ : C.Hom B) (x : ∀ i, C.Point L (n i)), Independent x :=
  let ⟨C, h, x, _, i⟩ := exists_plain 𝓖 B; ⟨C, h, x, i⟩

end FormsAsCovers.Powers.Shtuka.Base
