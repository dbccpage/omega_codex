import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.IsometryEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.NearlyInvertibleEnv

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP Classical
open MumfordTateTateForms.N (mx Tri)
open MumfordTateTateForms.LU (PadicSubfieldElementCondition)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open MumfordTateTateForms.LU (ExtendsOnConstants RelatedPadicPoints ExtendsTaylorMap exists_extendsTaylorMap_X_eq vlift exists_algebraic_approximation_coeff exists_separated_branches exists_left_inverse_up_to_prime_pow exists_lagrange_interpolation_mod_ideal exists_mul_factorial_eq_p_pow)
open MvPowerSeries (coeff constantCoeff)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax} {π : c.Pt p}
variable {ι κ μ : ExponentialSizeIndexSets c.b} {e e' : BoxSides c.b c.V} {Λ Λ' : π.Loc}
namespace Cx.Pt.Loc
theorem ev_choice {X : ℕ → Type} [∀ j, Nonempty (X j)] {r : ∀ j, X j → Prop} {𝒰 : Filter ℕ} (h : ∀ᶠ j in 𝒰, ∃ x, r j x) : ∃ f : ∀ j, X j, ∀ᶠ j in 𝒰, r j (f j) :=
  ⟨fun j => epsilon (r j), h.mono fun _ => epsilon_spec⟩
theorem Fit.of {E} (W : Λ.Fit e E) (h : Λ'.o = Λ.o) (h' : Λ'.a = Λ.a) : Λ'.Fit e E := let ⟨g, e', r, X, a⟩ := W; ⟨g, e', r, ⟨X.1, by rw [h, h']; exact X.2⟩, a⟩
theorem uni_perm (t : ∀ j, Equiv.Perm (ι.ι j)) : Uni (ι := ι) (κ := ι) (fun j => mx ℤ (t j)) ∧ ∀ j (S : Type) [CommRing S], mx S (t j) = (mx ℤ (t j)).map (Int.cast : ℤ → S) :=
  ⟨⟨fun j => mx ℤ (t j).symm, fun j => by constructor <;> (rw [functionMatrix_mul₂]; ext; simp [mx, one_apply])⟩, fun _ _ _ => by ext; simp [mx]⟩
variable (R : Le' (c := c) 4 1 (π.r ·))
include R
theorem localValues_under_change (Λ Λ' : π.Loc) (ha : Λ'.a = Λ.a) (hs : ∀ j, Set.range (Λ'.sh j) = Set.range (Λ.sh j)) :
    ∃ (T : ∀ j, Matrix (Λ'.B.ι j) (Λ.B.ι j) (MvPowerSeries (Fin n) (π.o.O j))) (r : ∀ j, π.o.O j),
    ∀ (o : BoxSides c.b (Fin n)) (t : Mat π.o.O (o.ix.mul Λ'.B) (o.ix.mul Λ.B)), (∀ j y x, t j y x = jm (o.e j) (T j y.2 x.2) y.1 x.1) → π.w.S.AsymptoticMatrixCondition t ∧
      (∀ᶠ j in c.UU, ∀ y x, (t j y x ≠ 0 → Λ'.sh j y.2.1 = Λ.sh j x.2.1 ∧ ∀ u, Λ'.w j u = Λ.w j u → (y.2.2 u : ℕ) = x.2.2 u) ∧
        ((∀ u, jm (o.e j) (Λ'.w j u) = jm _ (Λ.w j u)) → t j y x = if y.1 = x.1 ∧ Λ'.sh j y.2.1 = Λ.sh j x.2.1 ∧ ∀ u, (y.2.2 u : ℕ) = x.2.2 u then r j else 0)) ∧
      ∀ ψ h ψ' h' (ι : ExponentialSizeIndexSets c.b) u, WholeJets ({ Λ with o := o, ψ := ψ, eq := h } : π.Loc) e → Fam (ι := ι) e u → Loc.bar ({ Λ' with o := o, ψ := ψ', eq := h' } : π.Loc) u =
        π.w.S.op (ι := (ι.mul o.ix).mul Λ.B) (κ := (ι.mul o.ix).mul Λ'.B) (fun j y x => if y.1.1 = x.1.1 then t j (y.1.2, y.2) (x.1.2, x.2) else 0)
          (Loc.bar ({ Λ with o := o, ψ := ψ, eq := h } : π.Loc) u) := by
  have i' := Λ'.iw
  have m' := Λ'.tm
  obtain ⟨Sh, sh, o', a, w, ψ₀, N, s₀, t₀, e₀⟩ := Λ'
  obtain rfl : a = Λ.a := ha
  have ε : ∀ j, ∃ ε : Sh.ι j ≃ Λ.Sh.ι j, ∀ y x, sh j y = Λ.sh j x ↔ x = ε y := fun j =>
    ⟨(sh j).toEquivRange.trans ((Equiv.subtypeEquivRight (Set.ext_iff.1 (hs j))).trans (Λ.sh j).toEquivRange.symm), fun y x => by
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.eq_symm_apply, eq_comm]; exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩⟩
  choose ε hε using ε
  have i := (Λ.iw.and i').mono fun j (i : _ ∧ π.FrameCondition₂ j (N j) (w j)) => And.intro (i.1.mono (Nat.le_add_right _ (N j))) (i.2.mono (Nat.le_add_left _ (Λ.N j)))
  obtain ⟨T, hT⟩ := ev_choice (i.mono fun j i => exists_comm.1 (lag i.1 i.2 (Λ.a.e j)))
  let M := fun j => (Λ.N j + 1) * ∑ u, Λ.a.e j u + (N j + 1) * ∑ u, Λ.a.e j u
  have lM : ∀ (s : ℕ) (f : ℕ → ℕ), (∀ j, f j ≤ s * M j) → Lil c.b (f ·) (π.r ·) := fun s f h => squeeze_zero (g := fun j => s * ((M j : ℝ) / π.r j)) (fun _ => by positivity) (fun j => by
    beta_reduce; rw [← mul_div_assoc]; gcongr; exact_mod_cast h j) (mul_zero (s : ℝ) ▸ (Λ.tm.add m'.2).2.const_mul (s : ℝ))
  have bM : ∀ j, (Λ.N j + N j) * ∑ u, Λ.a.e j u ≤ M j := fun j => by simp only [M]; nlinarith [Nat.zero_le (∑ u, Λ.a.e j u)]
  have P := (hT.and i).mono fun j ⟨⟨_, a, _, a', _⟩, i⟩ => nearInverseCondition_of_interpolation i.1 (bM j) (fun x y => (a x y).2) a'
  refine ⟨fun j y x => if sh j y.1 = Λ.sh j x.1 then π.o.rs j (T j y.2 x.2) else 0, fun j => p ^ ((2 * (Λ.N j + N j) + 1) * ∑ u, Λ.a.e j u), fun o t ht => ?_⟩
  have q : π.w.S.AsymptoticMatrixCondition t := nearlyInvertible_reindex_block (nearlyInvertible_of_rank_ge (ι := Λ.a.ix.mul o.ix) (.refl _) (lM 4 _ fun j => by simp only [M]; nlinarith [Nat.zero_le (∑ u, Λ.a.e j u)])
    ((P.and i).mono fun j P => P.1.rk P.2.2 (bM j))) ε fun j y x => by rw [ht]; simp only [hε]; split_ifs; exacts [rfl, by simp [jm]]
  refine ⟨q, hT.mono fun j ⟨_, _, _, _, a⟩ y x => reduced_entry_support a _ _ _ _ _ (ht j y x), fun ψ h ψ' h' ι u W f => ?_⟩
  · have W' : WholeJets ⟨Sh, sh, o, Λ.a, w, ψ', N, s₀, t₀, h'⟩ e := W
    obtain ⟨e₁, u₁, U, X⟩ := W.up f
    have Q := nearlyInvertible_kroneckerOne (ι := ι) q
    have V := bar_V R W f
    have V' := bar_V R W' f
    refine ext_le fun s => ⟨?_, ((val_op Q).trans ((V s).1.trans (V' s).1.symm)).le⟩
    obtain ⟨y, a⟩ := cl_surj ((π.w.D.red u₁).step s)
    have TM : ∀ N' : ℕ → ℕ, (∀ j, N' j ≤ Λ.N j + N j) → ∀ᶠ j in c.UU, N' j * ∑ u, Λ.a.e j u ≤ M j := fun _ h => .of_forall fun j => (Nat.mul_le_mul_right _ (h j)).trans (bM j)
    have A' := V'.im R X (Tm.add (m := M) ⟨TM _ fun _ => Nat.le_add_left _ _, lM 1 M fun _ => (one_mul _).ge⟩ (lM 2 (fun j => (2 * (Λ.N j + N j) + 1) * ∑ u, Λ.a.e j u) fun j => by
      simp only [M]; nlinarith [Nat.zero_le (∑ u, Λ.a.e j u)])) (IsLinked₂.up U) s y a
    have A := cl_op Q (V.im (m := M) R X ⟨TM _ fun _ => Nat.le_add_right _ _, lM 1 M fun _ => (one_mul _).ge⟩ (IsLinked₂.up U) s y a)
    rw [← A, ← A']
    refine UltrafilterModuleSystem.cl_mono ?_
    filter_upwards [P, Λ.gp, X.le] with j P G l
    rw [Sub.map_map]
    refine map_cg (fun y s => ?_) _
    have := P.mul l G (ε j) (t := fun y x => if y.1.1 = x.1.1 then t j (y.1.2, y.2) (x.1.2, x.2) else 0) (fun y x => if_congr .rfl ((ht j _ _).trans (congrArg (jm _ · _ _) (if_congr (hε j _ _) rfl rfl))) rfl) y s
    rw [ph, ← (hε j _ _).2 rfl] at this
    rw [Matrix.mul_apply]
    exact this
theorem bar_family_of_whole (W : WholeJets Λ e) : Bar Λ e fun _ => {u | Fam e u} where
  val ι u f := have h := bar_V R W f
    ⟨h.grd R W, law_eq fun t => (h t).1, h.pc.1, fun κ r t t' i => V.bar R (h.mv ⟨t', i⟩ r) W ((family_copy_and_op W.1 ι).2 κ r _ u (Uni.qi ⟨t', i⟩ _) f)⟩
  const _ := bar_cst R W
  blk ι u f u' f' y y' a a' := (((bar_V R W f).pc.2 y a).and ((bar_V R W f').pc.2 y' a')).mono fun q h r t => by
    rw [show (fun j => mx (π.o.O j) (t j)) = _ from funext fun j => (uni_perm t).2 j _, show (fun j => mx K (t j)) = _ from funext fun j => (uni_perm t).2 j _]
    exact h.1.lip (IsLinked₂.refl f).nice (h.2.mv (uni_perm t).1 r)
  chg Λ' ho ha hs := by
    obtain ⟨T, r, h⟩ := localValues_under_change (e := e) R Λ Λ' ha hs
    obtain ⟨Sh, sh, o, a, w, ψ, N, s₀, t₀, e₀⟩ := Λ'
    obtain rfl : o = Λ.o := ho
    obtain ⟨q, a, b⟩ := h Λ.o _ fun _ _ _ => rfl
    exact ⟨_, q, a.mono fun _ a y x => (a y x).1, fun ι u f => b Λ.ψ Λ.eq ψ e₀ ι u W f⟩
  sub Λ' f ho ha hw hf ι u g y a := by
    have V' := bar_V R (W.of ho ha) g
    obtain ⟨Sh, sh, o, a, w, ψ, N, ⟨C, s₀⟩, t₀, e₀⟩ := Λ'
    obtain rfl : o = Λ.o := ho
    obtain rfl : a = Λ.a := ha
    obtain rfl : w = Λ.w := hw
    refine (bar_V R W g).sub f (C := C) (s₀.mono fun j s => ?_) (IsLinked₂.refl g).nice (V'.congr (.of_forall fun j => funext fun q => ?_)) a
    · rw [card_prod, card_prod]
      exact_mod_cast (Nat.mul_le_mul_right _ ((card_le_of_embedding (Λ.sh j)).trans s)).trans_eq (mul_assoc ..)
    · rw [χ, χ, ph, ph, (hf j q).1, show (f j q).2 = q.2 from funext fun u => Fin.ext ((hf j q).2 u)]
end Cx.Pt.Loc
theorem whole_jets_isometric_on_low : WholeJetsIsometricOnLow := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W R =>
  ⟨Loc.bar_family_of_whole R W, fun X _ _ f => (Loc.bar_V R W f).val R X f, fun _ _ => Loc.bar_iso R W⟩

end TranscendenceDegreeOne.E
