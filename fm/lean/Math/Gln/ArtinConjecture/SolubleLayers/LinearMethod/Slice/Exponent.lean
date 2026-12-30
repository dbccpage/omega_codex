import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Separation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Exponent.AbelianLayer
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Charts
open G (Spec Full SkewPair polys rk deg Distinct)
open G.Can (BundledLayer Case Ker)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O O' ι κ σ : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe}

open G.Can.Exp.SliceExponent₂ R.Setting.Layer

theorem BoundaryTwistExponent.eventually_gen (hM : M.Laws) (am : M.Ample) (c : Case D.toR) (ab : c.L.Abelian)
    (en : G.enough (rk D.toR D.K) ≤ c.Q.card) : ∀ᶠ y : Gen X in big X, y.x.Anti → G.Can.Exp.SliceExponent₂.Gen M c.L y c.Q := by
  filter_upwards [hM.eventually_sep am c.safe ab c.splits en, hM.eventually_reg am, eventually_unram X (lay c.safe),
    hM.eventually_universal am (c.splits.mono le_top)] with y sep r un univ a
  refine ⟨⟨hM, c.safe, ab, c.splits, a.thru _, r, un⟩, by simpa using en, univ (a.thru _), fun x hx ne => ?_⟩
  obtain ⟨k, hk⟩ := G.Can.Exp.SliceExponent₂.exists_pow y.V.O c.L
  simp only [pol_even (hx _)]
  exact sep a (fun b => (Units.coeHom _).comp (x b)) k (fun b g => congrArg Units.val (pow_eq_one_of_apply_sigma_eq_one hk (hx b) g))
    fun e => ne (MonoidHom.ext fun g => Units.ext congr($e g))

theorem Meas.Laws.eventually_hasExp (hM : M.Laws) (am : M.Ample) (𝓒 : Finset (Case D.toR)) : ∃ 𝓒' : Finset (Case D.toR),
    ∀ᶠ y : Gen X in big X, y.x.Anti → ∀ P : Ker D.toR y.Ω, (∀ c ∈ 𝓒', M.Solves y P c) → ∃ m : ℕ, ¬ p ∣ m ∧ ∀ c ∈ 𝓒, M.HasExp y m P c := by
  classical
  let I := {x : 𝓒 // x.1.L.Abelian}
  obtain ⟨B, ab, le⟩ : ∃ B : D.Layer, B.Abelian ∧ ∀ i : I, B ≤ i.1.1.L :=
    ⟨Finset.univ.inf fun i : I => i.1.1.L, Finset.inf_induction isAnticyclotomic_top.abelian (fun _ h _ k => h.inf k) fun i _ => i.2,
      fun i => Finset.inf_le (Finset.mem_univ i)⟩
  have sub : ∀ i : I, i.1.1.Q ⊆ 𝓒.biUnion (·.Q) := fun i => Finset.subset_biUnion_of_mem _ i.1.2
  obtain ⟨k, hk⟩ := B.exists_pow_toGal_eq_one
  obtain ⟨Y, τ, an, hτ, hy, sp, sf⟩ := G.Can.Exp.SliceExponent₂.exists_aux B (𝓒.biUnion (·.Q))
    (fun q h => let ⟨x, _, h⟩ := Finset.mem_biUnion.1 h; (x.splits.mono le_top).split q h) (k + 1)
  obtain ⟨Q₀, h0, en, hQ⟩ := G.Can.Exp.exists_probes_card_ge_splits_union (ab.inf an.abelian) (𝓒.biUnion (·.Q)) (G.enough (rk D.toR D.K))
  let c₀ : Case D.toR := ⟨Y, Q₀, an.safe, h0.mono inf_le_right⟩
  let c (i : I) : Case D.toR := ⟨i.1.1.L ⊓ Y, i.1.1.Q ∪ Q₀, sf _ (le i) i.2 i.1.1.safe, hQ _ _ (inf_le_inf_right _ (le i)) (sub i)
    (i.1.1.splits.inf ⟨i.1.1.splits.distinct, fun q h => sp q (sub i h)⟩)⟩
  refine ⟨insert c₀ (Finset.univ.image c), ?_⟩
  filter_upwards [BoundaryTwistExponent.eventually_gen hM am c₀ an.abelian en, Filter.eventually_all.2 fun i =>
    BoundaryTwistExponent.eventually_gen hM am (c i) (i.2.inf an.abelian) (en.trans (Finset.card_le_card Finset.subset_union_right))]
    with χ g₀ gi a P hP
  obtain ⟨y, pr, hy⟩ := hy χ.V.O
  have ey := map_sg_eq_one_of_pow_eq_one hy
  obtain ⟨m, cop, hm, -⟩ := (g₀ a).exists_exp (hP c₀ (Finset.mem_insert_self _ _)) ey pr hy
  refine ⟨m, (Fact.out : p.Prime).coprime_iff_not_dvd.1 cop.symm.coprime_mul_left, fun x hx xab t b ν k' hν => ?_⟩
  let i : I := ⟨⟨x, hx⟩, xab⟩
  let η := ν.toHomUnits
  specialize gi i a
  have s := hP (c i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have l1 : (c i).L ≤ x.L := inf_le_left
  have l2 : (c i).L ≤ Y := inf_le_right
  obtain ⟨m', -, h1, h2⟩ := gi.exists_exp s (y := y.comp (R.Setting.Layer.res l2)) (τ := (c i).L.toGal τ) ey pr fun _ => hy _
  have eq : y ^ m' = y ^ m := G.Can.Exp.SliceExponent₂.Gen.inj (L := Y) (g₀ a) (by simp [ey]) (by simp [ey])
    (Eq.trans (Eq.symm (Has.down (η := y ^ m') gi.toFit s.toShape l2 Finset.subset_union_right h1)) hm)
  have eη := map_sg_eq_one_of_pow_eq_one (x := η) (k := k') fun g => Units.ext (hν g)
  have hη : ∀ g, η g ^ p ^ (k + 1) = 1 := (res_surjective (le i)).forall.2 (pow_eq_one_of_apply_sigma_eq_one (x := η.comp (R.Setting.Layer.res (le i)))
    (B.toGal_surjective.forall.2 fun g e => by rw [pow_succ, pow_mul, hk g ((quadraticCharacter_toGal_eq_one_iff g).1 e), one_pow]) eη)
  replace h2 := h2 (η.comp (R.Setting.Layer.res l1)) eη ((congrArg η (x.L.toGal_eq_one.2 (le i hτ))).trans (map_one η))
    (fun _ => hη _) t b
  have h3 := Has.down (Q := x.Q) (t := t) (x := η * cond b (omG χ.V.O x.L) 1) (η := η ^ m' * cond b (omG χ.V.O x.L) 1)
    gi.toFit s.toShape l1 Finset.subset_union_left (by rw [comp_branch, comp_branch]; exact h2)
  refine Eq.trans ?_ (Eq.trans h3 ?_)
  · simp only [val_branch, map_mul, map_intCast]; rfl
  · rw [pol_mul (by simp [eη]), ← G.Can.Exp.SliceExponent₂.inflatedCharacter_toHomUnits_pow, show η ^ m' = η ^ m from MonoidHom.ext fun g =>
      pow_eq_pow_of_modEq (pr.eq_orderOf ▸ pow_eq_pow_iff_modEq.1 congr($eq (Y.toGal τ))) (hη g)]

end ArtinSoluble.L.SliceTheory
