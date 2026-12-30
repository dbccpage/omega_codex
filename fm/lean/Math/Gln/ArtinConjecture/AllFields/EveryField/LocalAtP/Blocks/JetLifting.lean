import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Blocks.GenericBlock
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.LocalBlocks₂
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
variable {E : Scal O} {R R' : ArtinLocalAlgebra E.κ} {V : ℕ → Ideal (𝔹 O D)} {I : Ideal (𝔹 O D)} {m : ℕ} {z : 𝔹 O D →ₐ[O] E.Λ}

variable (I m z) in
structure Steps : Prop where
  loc : IsLocalHom z
  le : I ≤ RingHom.ker z
  tri : ordinaryBlockIdeal O D ⊔ parallelBlockIdeal O D ≤ RingHom.ker z
  step : ∀ {R} (x : Tay E (𝔹 O D) R) {K}, SocleIdeal K → x.pt = z → (∀ r ∈ I, x.f r ∈ K) → x.f (uB O D).w ^ m = 0 → ordinaryBlockIdeal O D ⊔ parallelBlockIdeal O D ≤ (x.comp (dgH O D)).ker →
    ∃ y : Tay E _ R, y.pt = z ∧ (∀ r, y.f r - x.f r ∈ K) ∧ (bk y.f).δ = (bk x.f).δ ∧ y.f (uB O D).w = x.f (uB O D).w ∧ I ≤ y.ker

theorem w_tri : (uB O D).w ∈ ordinaryBlockIdeal O D := Ideal.mem_sup_right (Ideal.subset_span (.inl rfl))
theorem triB_sup_parB_le_comap_dgH : ordinaryBlockIdeal O D ⊔ parallelBlockIdeal O D ≤ (blks O D ⊔ parallelBlockIdeal O D).comap (dgH O D) := sup_le (triangularBlockIdeal_le_comap_diagonalHom.trans (Ideal.comap_mono le_sup_left)) parallelBlockIdeal_le_comap_diagonalHom

variable (E) in
theorem p_ne : (p : E.Λ) ≠ 0 := fun h => by simpa [NeZero.ne p] using congrArg (algebraMap _ E.κ) h

theorem steps_of {J u} (rb : IsFlatRibbon I J (uB O D).w m u) (loc : IsLocalHom z) (ge : genericBlockIdeal O D ≤ RingHom.ker z) (ne : z u ≠ 0) (sp : Split z J (dgH O D))
    (le : J ≤ ordinaryBlockIdeal O D ⊔ parallelBlockIdeal O D) (d : J ≤ I.comap (dgH O D)) : Steps I (m + 1) z := by
  have t := triangular_sup_parallel_le_genericBlockIdeal.trans ge
  refine ⟨loc, fun r m => (mul_eq_zero.1 ((map_mul ..).symm.trans (t (le (rb.le r m))))).resolve_left ne, t, ?_⟩
  rintro R x K so rfl mem nil k
  obtain ⟨y, pt, sub, e, h⟩ := rb.step ne sp so (le.trans t) mem nil fun r m => by rw [← diagonalHom_idem]; exact ⟨d m, k (le m)⟩
  have := congrArg bk (AlgHom.ext e : y.f.comp (dgH O D) = x.f.comp (dgH O D))
  rw [bk_comp_dgH, bk_comp_dgH] at this
  exact ⟨y, pt, sub, (congrArg Blk.δ this :), h⟩

section
variable (h : RankInduction₂.IsLocal V (genericBlockIdeal O D))
include h

theorem le_ordinaryBlockIdeal : V (m + 1) ≤ ordinaryBlockComponent O D := (h.anti m.succ_pos).trans h.one.le
omit h in
theorem sat_gen : sat (ordinaryBlockIdeal O D) (genericBlockIdeal O D) = ordinaryBlockComponent O D := sat_ordinaryBlockIdeal genB_prime (le_sup_left.trans triangular_sup_parallel_le_genericBlockIdeal) uniserial.char

theorem tri_le (m) : ordinaryBlockIdeal O D ≤ sat (.span {(uB O D).w} ⊔ V m) (genericBlockIdeal O D) :=
  (le_sat genB_prime).trans (by simpa only [sat_gen, h.one, pow_one, sup_comm] using h.toIsRibbon.le_sat h.flatAt genB_prime 1 m)

theorem steps (m) : ∃ u ∉ genericBlockIdeal O D, ∀ (E : Scal O) (z : 𝔹 O D →ₐ[O] E.Λ), IsLocalHom z → genericBlockIdeal O D ≤ RingHom.ker z → z u ≠ 0 → Steps (V (m + 1)) (m + 1) z := by
  obtain ⟨u, hu, rb⟩ := exists_notMem_and_ribbon (m := m) genB_prime (noeth le_rfl) (h.ge _) le_sup_left w_tri ((le_ordinaryBlockIdeal h).trans sat_gen.ge) (tri_le h (m + 1))
    fun r k => by rw [sup_comm]; exact h.toIsRibbon.le_sat h.flatAt genB_prime _ _ ((h.mul m r).1 k)
  exact ⟨u, hu, fun E z l ge ne => steps_of rb l ge ne (split_tri l (p_ne E) (le_sup_left.trans (triangular_sup_parallel_le_genericBlockIdeal.trans ge))) le_sup_left
    (triangularBlockIdeal_le_comap_diagonalHom.trans (Ideal.comap_mono (h.ge _)))⟩

theorem steps_par (a : HasArc V (m + 1)) : ∃ u ∉ genericBlockIdeal O D, ∀ (E : Scal O) (z : 𝔹 O D →ₐ[O] E.Λ), IsLocalHom z → genericBlockIdeal O D ≤ RingHom.ker z → z u ≠ 0 →
    Steps (V (m + 1) ⊔ parallelBlockIdeal O D) (m + 1) z := by
  have q := genB_prime (O := O) (D := D)
  have ge : ordinaryBlockIdeal O D ⊔ parallelBlockIdeal O D ≤ sat (.span {(uB O D).w} ⊔ (V (m + 1) ⊔ parallelBlockIdeal O D)) (genericBlockIdeal O D) :=
    sup_le ((tri_le h _).trans (sat_mono (sup_le_sup_left le_sup_left _) le_rfl)) ((le_sup_of_le_right le_sup_right).trans (le_sat q))
  have flat {U : Type} [CommRing U] {I 𝔭 : Ideal U} (q : 𝔭.IsPrime) {w r} (ge : 𝔭 ≤ sat (.span {w} ⊔ I) 𝔭) (mem : w * r ∈ I) (k) :
      w ^ k ∉ sat I 𝔭 → r ∈ sat (.span {w ^ k} ⊔ I) 𝔭 := by
    induction k with
    | zero => exact fun _ => le_sat q (by simp)
    | succ k ih =>
      intro n
      obtain ⟨u, hu, e⟩ := (mem_sat q).1 (ih fun h => n (pow_succ w k ▸ Ideal.mul_mem_right _ _ h))
      obtain ⟨s, i, mi, e⟩ := Ideal.mem_span_singleton_sup.1 e
      obtain ⟨v, hv, f⟩ := (mem_sat q).1 (ge (by_contra fun hs => n ((mem_sat q).2 ⟨s, hs, by
        rw [show s * w ^ (k + 1) = u * (w * r) - w * i by linear_combination w * e]; exact I.sub_mem (I.mul_mem_left _ mem) (I.mul_mem_left _ mi)⟩)))
      obtain ⟨t, j, mj, f⟩ := Ideal.mem_span_singleton_sup.1 f
      exact (mem_sat q).2 ⟨_, q.mul_notMem hv hu, Ideal.mem_span_singleton_sup.2 ⟨t, _, I.add_mem (I.mul_mem_left v mi) (I.mul_mem_left (w ^ k) mj),
        by linear_combination v * e + w ^ k * f⟩⟩
  obtain ⟨u, hu, rb⟩ := exists_notMem_and_ribbon (m := m) q (noeth le_rfl) (le_sup_of_le_left (h.ge _)) (le_sup_of_le_left le_sup_left) (Ideal.mem_sup_left w_tri)
    (sup_le ((le_ordinaryBlockIdeal h).trans (sat_gen.ge.trans (sat_mono le_sup_left le_rfl))) (le_sup_right.trans (le_sat q))) ge fun r k =>
    flat q (fun s m => let ⟨v, hv, m⟩ := (mem_sat diaB_isPrime).1 m; let ⟨u, hu, m⟩ := (mem_sat q).1 (ge m)
      (mem_sat q).2 ⟨_, q.mul_notMem hu (mt (genericBlockIdeal_le_parallelDiagonalBlockIdeal ·) hv), by rwa [mul_assoc]⟩) k m (a m m.lt_succ_self)
  exact ⟨u, hu, fun E z l ge ne => steps_of rb l ge ne (split_par l (p_ne E) (le_sup_left.trans (triangular_sup_parallel_le_genericBlockIdeal.trans ge))) le_rfl
    (triB_sup_parB_le_comap_dgH.trans (Ideal.comap_mono (sup_le_sup_right (h.ge _) _)))⟩

theorem of_strict {x y : Tay E (𝔹 O D) R} {K} (so : SocleIdeal K) (sub : ∀ r, y.f r - x.f r ∈ K) (t : ordinaryBlockIdeal O D ≤ x.prime) (mem : V (m + 1) ≤ x.ker)
    (bl : blks O D ≤ y.ker) (w : (bk y.f).w = (bk x.f).w) (δ : (bk y.f).δ = (bk x.f).δ)
    (c : ∀ (v : DistinguishedWildPrimes D) g i j, j ≤ i → sd (up v.1.1) ((bk y.f).c v) g i j = sd (up v.1.1) ((bk x.f).c v) g i j) : V (m + 1) ≤ y.ker := by
  refine fun r k => (sat_eqIdeal so sub (J := ordinaryBlockIdeal O D) (sup_le (fun r k => ⟨t (Ideal.mem_sup_left k), (bl k).trans (mem (h.ge _ k)).symm⟩)
    (Ideal.span_le.2 fun r k => ⟨t (Ideal.mem_sup_right (Ideal.subset_span k)), ?_⟩))
    ((sat_ordinaryBlockIdeal (RingHom.ker_isPrime x.pt) t (by simpa using p_ne E)).ge (le_ordinaryBlockIdeal h k))).2.trans (mem k)
  have e (v : DistinguishedWildPrimes D) (g i j) (o : Out (up v.1.1) i j ∨ i = j) : y.f ((uB O D).c v g i j) = x.f ((uB O D).c v g i j) := by
    have c := c v
    cases u : up v.1.1 <;> rw [u] at c o
    exacts [inv_inv g ▸ c g⁻¹ j i (le_of_lt_or_eq o), c g i j (le_of_lt_or_eq (o.imp_right .symm))]
  obtain rfl | ⟨v, g, i, j, ⟨o, rfl⟩ | rfl⟩ := k
  exacts [w, e v g i j (.inl o), by rw [map_sub, map_sub]; exact congrArg₂ _ (e v g i i (.inr rfl)) (congrFun₃ δ v g i)]
end

structure JetWithConstantDelta (I : Ideal (𝔹 O D)) (z : 𝔹 O D →ₐ[O] E.Λ) (w : R) (y : Tay E (𝔹 O D) R) : Prop where
  pt : y.pt = z
  le : I ≤ y.ker
  w : y.f (uB O D).w = w
  δ : (bk y.f).δ = ((bk z).map (algebraMap _ R)).δ

variable (R z) in
def cst : Tay E (𝔹 O D) R := ⟨(Algebra.algHom O E.Λ R).comp z, z, fun _ => Lat.r_const _, _, Submodule.fg_range (Algebra.linearMap E.Λ R), fun a => ⟨z a, rfl⟩⟩
theorem cst_ker : RingHom.ker z ≤ (cst R z).ker := fun _ h => (congrArg (algebraMap E.Λ R) h).trans (map_zero _)

theorem le_ker_comp {U U' : Type} [CommRing U] [CommRing U'] [Algebra O U] [Algebra O U'] {x : Tay E U R} {g : U' →ₐ[O] U} {I : Ideal U} {J : Ideal U'}
    (a : J ≤ I.comap g) (b : I ≤ x.ker) : J ≤ (x.comp g).ker := fun _ m => b (a m)

theorem δ_iff {x y : Tay E (𝔹 O D) R} : (bk x.f).δ = (bk y.f).δ ↔ ∀ v g i, x.f (Ser.X O (.δ v g i)) = y.f (Ser.X O (.δ v g i)) := by
  simp only [← bk_co_eq_apply_X, Blk.co, sub_left_inj, funext_iff]

theorem Steps.raise (s : Steps I m z) {f : R →ₐ[E.κ] R'} (su : Function.Surjective f) {K} (so : SocleIdeal K) (ker : ∀ a, f a = 0 ↔ a ∈ K) {w : R} (nil : w ^ m = 0)
    {y' : Tay E _ R'} (on : JetWithConstantDelta I z (f w) y') : ∃ y, JetWithConstantDelta I z w y ∧ ∀ r, f (y.f r) = y'.f r := by
  have := s.loc
  obtain ⟨M, fg, bd⟩ := (cst R z).fin
  obtain ⟨c, ⟨pt, X⟩, -⟩ := Tay.existsUnique (R := R) z (a := fun a => if a = .w then w else (cst R z).f (Ser.X O a))
    (fun a => by
      split_ifs with e
      · rw [e, (IsNilpotent.map ⟨m, nil⟩ R.r).eq_zero, show z (Ser.X O .w) = 0 from s.tri (Ideal.mem_sup_left w_tri), map_zero]
      · exact (cst R z).res _)
    (((Submodule.fg_span_singleton w).sup fg).of_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun a => by
      split_ifs; exacts [Submodule.mem_sup_left (Submodule.subset_span rfl), Submodule.mem_sup_right (bd _)])))
  obtain ⟨x, rfl, hx⟩ := exists_lift_agreeing_on_variables c y' (pt ▸ this) (on.pt.trans pt.symm) su
  have cw := (X .w).trans (if_pos rfl)
  have xw : x.f (uB O D).w = w := (hx .w (cw ▸ on.w)).trans cw
  have xδ : (bk x.f).δ = (bk (cst R z).f).δ := δ_iff.2 fun v g i => by
    have k := (X (.δ v g i)).trans (if_neg nofun)
    exact (hx _ (by rw [k]; exact ((δ_iff (y := cst R' z)).1 on.δ v g i).trans (f.commutes _).symm)).trans k
  obtain ⟨y, pt, sub, δ, yw, le⟩ := s.step x so on.pt (fun r m => (ker _).1 (on.le m)) (by rwa [xw]) (by
    rw [← jet_ext ((cst R z).comp (dgH O D)) (RealPair.loc_comp this _) (y' := x.comp _) (by rw [Tay.comp_f, Tay.comp_f, bk_comp_dgH, bk_comp_dgH, dg, dg, xδ])]
    exact le_ker_comp triB_sup_parB_le_comap_dgH (((sup_le_sup_right le_sup_left _).trans s.tri).trans cst_ker))
  exact ⟨y, ⟨pt, le, yw.trans xw, δ.trans xδ⟩, fun r => sub_eq_zero.1 ((map_sub f _ _).symm.trans ((ker _).2 (sub r)))⟩

theorem Steps.exists_on (s : Steps I m z) (R : ArtinLocalAlgebra E.κ) : ∀ w : R, w ^ m = 0 → ∃ y, JetWithConstantDelta I z w y := by
  induction R using artinian_small_extension_induction with
  | zero R inj => exact fun w nil => ⟨cst R z, rfl, s.le.trans cst_ker,
      (cst_ker (s.tri (Ideal.mem_sup_left w_tri))).trans (inj (by rw [(IsNilpotent.map ⟨m, nil⟩ R.r).eq_zero, map_zero])), rfl⟩
  | step R R' f ϑ _ so su ker ih =>
    intro w nil
    obtain ⟨y, on⟩ := ih (f w) (by rw [← map_pow, nil, map_zero])
    exact (s.raise su so ker nil on).imp fun _ => And.left

theorem exists_artinLocal_jet (κ : Type) [Field κ] (k) : ∃ (U : ArtinLocalAlgebra κ) (w : U), RealPair.IsJetRing k w := by
  obtain ⟨R, j, y, nil, ne⟩ := Form.exists_var (Form.base κ) k
  obtain ⟨U, u, G⟩ := Form.exists_generic (κ := κ) (ι := Unit) (fun _ v => v () ^ (k + 1) = 0) (k + 1) (fun _ _ h _ => h) R (fun _ => y) nil
  refine ⟨U, u (), by simpa [Form.Gen, Set.range_unique] using G.gen, fun i => ⟨fun e => by_contra fun lt => ?_,
    fun l => pow_eq_zero_of_le l (G.sep _ fun S f h => by simpa using h)⟩⟩
  obtain ⟨f, h⟩ := G.hom R (fun _ => y) nil
  exact one_ne_zero (ne 1 (by rw [← show f (u ()) = y from congrFun h (), ← map_pow, pow_eq_zero_of_le (by omega) e, map_zero, zero_mul]))

theorem exists_arc (h : RankInduction₂.IsLocal V (genericBlockIdeal O D)) (a : HasArc V (m + 1)) : ∃ u ∉ genericBlockIdeal O D, ∀ (E : Scal O) (z : 𝔹 O D →ₐ[O] E.Λ), IsLocalHom z →
    genericBlockIdeal O D ≤ RingHom.ker z → z u ≠ 0 → ∃ (R : ArtinLocalAlgebra E.κ) (w : R) (y : _), RealPair.IsJetRing m w ∧ JetWithConstantDelta (V (m + 1) ⊔ parallelBlockIdeal O D) z w y := by
  obtain ⟨u, hu, s⟩ := steps_par h a
  refine ⟨u, hu, fun E z l ge ne => ?_⟩
  obtain ⟨R, w, J⟩ := exists_artinLocal_jet E.κ m
  exact ⟨R, w, ((s E z l ge ne).exists_on R w J.pow).imp fun _ o => ⟨J, o⟩⟩

end ArtinAllFields.EF.LocalAtP.LocalBlocks₂
