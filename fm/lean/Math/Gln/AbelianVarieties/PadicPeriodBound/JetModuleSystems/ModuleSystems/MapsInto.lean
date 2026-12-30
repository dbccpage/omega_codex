import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.FixedRepresentatives

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP ValLat Classical PeriodBoundGradedLattices.Gd
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)]
namespace UltrafilterModuleSystem
variable {S : UltrafilterModuleSystem b R G} {ι κ μ ν ν' : ExponentialSizeIndexSets b} {j : ℕ} {x : S.X ι}
theorem into_stab (Γ : ∀ j, Subgroup (G j × (Matrix (ι.ι j) (ι.ι j) (R j))ˣ))
    (h : ∀ γ : ∀ j, Γ j, S.op (fun j => (γ j).1.2.1) (S.ren (fun j => (γ j).1.1) x) = x) :
    S.Into (fun j => {p | ∃ γ ∈ Γ j, p = (γ.1, γ.2.1)}) x x := into_iff.2 fun c =>
  let ⟨s, e, r⟩ := fix_rep Γ h c
  ⟨s, s, e.ge, e.le, .of_forall fun j _ ⟨γ, m, a⟩ => a ▸ (r j γ m).le⟩
theorem rename_eq_self_of_forall_eq_one {g : ∀ j, G j} (h : ∀ j, g j = 1) (x : S.X ι) : S.ren g x = x := fil_eq (S.U _) _ (identityValuationMap _) (fun x => (ultraproductMap_class _ _ _ _).trans_le
  (S.cls_le (.of_forall fun j => by rw [S.e_rn, h]; exact ((S.a j).one _ _).le))) x
theorem into_alg (𝒜 : ∀ j, Subalgebra (R j) (Matrix (ι.ι j) (ι.ι j) (R j))) (two : ∀ᶠ j in (b.U : Filter ℕ), 2 ≤ card (ν.ι j))
    (h : ∀ θ : Mat R (ι.mul ν) (ι.mul ν), (∀ j, IsUnit (θ j) ∧ ∀ q' q, (Matrix.of fun a' a => θ j (a', q') (a, q)) ∈ 𝒜 j) →
      S.op θ (S.cp 1 x) = S.cp 1 x) : S.Into (RenamingMatrixPairSets.of fun j => 𝒜 j) x x := into_iff.2 fun c => by
  let B := fun j (θ : Matrix (ι.ι j × ν.ι j) (ι.ι j × ν.ι j) (R j)) => ∀ q' q, (Matrix.of fun a' a => θ (a', q') (a, q)) ∈ 𝒜 j
  have mu : ∀ j θ θ', B j θ → B j θ' → B j (θ * θ') := fun j θ θ' a a' q' q => by
    convert (𝒜 j).sum_mem (t := Finset.univ) fun p _ => (𝒜 j).mul_mem (a q' p) (a' p q)
    ext; simp [mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right]
  have o : ∀ j, B j 1 := fun j q' q => by
    by_cases e : q' = q
    · convert (𝒜 j).one_mem; ext; simp [one_apply, e]
    · convert (𝒜 j).zero_mem; ext; simp [one_apply, e]
  have u : ∀ j, ∀ θ ∈ 𝒜 j, ∀ q' q, B j (1 + blE q' θ q) := fun j θ m q' q p' p => (𝒜 j).add_mem (o j p' p) (by
    by_cases e : p' = q' ∧ p = q
    · convert m; ext; simp [blE, e]
    · convert (𝒜 j).zero_mem; ext; simp [blE, e] : (Matrix.of fun a' a => blE q' θ q (a', p') (a, p)) ∈ 𝒜 j)
  obtain ⟨s, e, r⟩ := fix_rep (ι := ι.mul ν) (x := S.cp 1 x) (fun j =>
    { carrier := {γ | γ.1 = 1 ∧ B j γ.2.1 ∧ B j γ.2⁻¹.1}, one_mem' := ⟨rfl, o j, o j⟩
      mul_mem' := fun a a' => ⟨by rw [Prod.fst_mul, a.1, a'.1, one_mul], mu j _ _ a.2.1 a'.2.1, mu j _ _ a'.2.2 a.2.2⟩
      inv_mem' := fun a => ⟨inv_eq_one.2 a.1, a.2.2, a.2.1⟩ })
    (fun γ => by rw [rename_eq_self_of_forall_eq_one fun j => (γ j).2.1]; exact h _ fun j => ⟨(γ j).1.2.isUnit, (γ j).2.2.1⟩) c
  refine in_blE e.ge e.le (two.mono fun j two => ?_)
  have k : ∀ θ ∈ 𝒜 j, ∀ q' q, q ≠ q' → (S.e (s j)).map (blE q' θ q) ≤ S.e (s j) := fun θ m q' q n => by
    have i : ∀ θ θ' : Matrix (ι.ι j) (ι.ι j) (R j), θ + θ' = 0 → (1 + blE q' θ q) * (1 + blE q' θ' q) = 1 := fun θ θ' z => by
      rw [add_mul, mul_add, mul_add, blockElementary_mul, if_neg n, one_mul, one_mul, mul_one, add_zero, add_assoc, add_eq_left]
      ext y w; have := congrFun (congrFun z y.1) w.1
      simp only [blE, Matrix.add_apply, Matrix.zero_apply] at this ⊢; split_ifs <;> simp [add_comm, this]
    have := r j (1, ⟨_, _, i θ (-θ) (add_neg_cancel _), i (-θ) θ (neg_add_cancel _)⟩) ⟨rfl, u j _ m _ _, u j _ (neg_mem m) _ _⟩
    rw [rnR, (S.a j).one] at this
    rw [show blE q' θ q = (1 + blE q' θ q) + (-1 : R j) • 1 by simp]
    exact (sub_map_add_le_sup _ _ _).trans (sup_le this.le ((sub_map_smul_le _ _ _).trans (Sub.map_one _).le))
  intro θ m q' q
  by_cases n : q = q'
  · obtain ⟨p, n'⟩ := exists_ne_of_one_lt_card two q
    have := blockElementary_mul q' θ p p (1 : Matrix (ι.ι j) (ι.ι j) (R j)) q
    rw [if_pos rfl, mul_one] at this
    rw [← this, ← Sub.map_map]
    exact (Sub.map_mono _ (k _ (one_mem _) _ _ n'.symm)).trans (k _ m _ _ (n ▸ n'))
  · exact k _ m _ _ n
theorem split_iff (d : ∀ j, ι.ι j → ℕ) : S.gr d 1 x = x ↔ S.Into (RenamingMatrixPairSets.of fun j => Set.range fun c : ℕ → R j => diagonal (c ∘ d j)) x x := by
  have g : ∀ j s, S.e ((S.grV ι j (d j) ((1 : Rg G ι) j)).f s) = ⨆ a, pcR (d j) (d j a) (S.e s) := fun j s =>
    (S.embed_graded_one_eq_gradedTranslateSubmodule _ _).trans (iSup_congr fun _ => (S.a j).one _ _)
  refine ⟨fun h => into_iff.2 fun c => ?_, fun h => Fil.ext (funext fun c => ?_)⟩
  · obtain ⟨s, e⟩ := (S.U ι).surj (x.step c)
    have e' := (S.gr_step d 1 x e).symm.trans (congrArg (Fil.step · c) h)
    refine ⟨_, _, e'.ge, e'.le, .of_forall fun j p ⟨m, t, e⟩ => ?_⟩
    rw [m, rnR, (S.a j).one, ← e, g, FiniteLengthSystem.map_iSup]
    refine iSup_mono fun a => ?_
    rintro _ ⟨y, hy, rfl⟩
    convert Submodule.smul_mem _ (t (d j a)) hy using 1
    funext p
    rw [act_apply, Finset.sum_eq_single p (fun _ _ n => by simp [diagonal_apply, n.symm]) (by simp), Pi.smul_apply]
    by_cases n : d j p = d j a
    · simp [n]
    · rw [mem_vanishingOnSubmodule.1 (gradedPiece_le_vanishingOnSubmodule hy) p n, _root_.smul_zero, _root_.smul_zero]
  · obtain ⟨s, s', e, e', r⟩ := (into_iff.1 h c).eq
    refine eq_of_le_of_val_le ?_ (LengthPreservingMonotoneMap.hv _ _).ge
    rw [S.gr_step d 1 x e]
    refine le_trans (S.cls_le (r.mono fun j a => ?_)) e'.le
    rw [g]
    refine iSup_le fun p => (Sub.map_mono _ inf_le_left).trans (le_trans (le_of_eq ?_) (a (1, _) ⟨rfl, fun n => if n = d j p then 1 else 0, rfl⟩))
    rw [rnR, (S.a j).one]; congr 1
    ext u v; by_cases e : u = v <;> simp [pjR, diagonal_apply, e]
theorem cpinv {x : S.X (ι.mul ν)} (h : S.Into (RenamingMatrixPairSets.of fun j => Set.range fun c : Matrix (ν.ι j) (ν.ι j) (R j) =>
    (1 : Matrix (ι.ι j) _ _) ⊗ₖ c) x x) : ∃ y, x = S.cp 1 y := fil_of_range cpN_inf fun c => by
  obtain ⟨s, s', e, e', r⟩ := (into_iff.1 h c).eq
  refine ⟨(S.U ι).cls fun j => S.e.symm (⨆ q, (prB q (S.e (s j))).map 1), (ultraproductMap_class _ _ _ _).trans (le_antisymm
    ((S.cls_le (r.mono fun j a => ?_)).trans e'.le) (e.ge.trans (S.cls_le (.of_forall fun j => ?_))))⟩ <;>
    rw [S.embed_copies_one_eq_pi, OrderIso.apply_symm_apply]
  · refine pi_iSup_map_le_of_blockElementary fun q' q => le_trans (le_of_eq ?_) (a (1, _) ⟨rfl, single q' q 1, rfl⟩)
    rw [rnR, (S.a j).one]; congr 1
    ext u v; simp [blE, single_apply, eq_comm]
  · exact (le_pi_blockProjection _).trans (Sub.pi_mono fun q => le_iSup_of_le q (Sub.map_one _).ge)
theorem pi_rep {x : S.X (ι.mul ν)} {d : ∀ j, ν.ι j → ℕ} (i : ∀ j, Function.Injective (d j))
    (h : S.gr (ι := ι.mul ν) (fun j a => d j a.2) 1 x = x) (c) : ∃ t : ∀ j, ν.ι j → S.T ι j, (S.U _).cls (fun j => (S.piV ι ν j).f (t j)) = x.step c := by
  obtain ⟨s, s', e, e', r⟩ := (into_iff.1 ((split_iff _).1 h) c).eq
  refine ⟨fun j q => S.e.symm (⨆ _ : Unit, (prB q (S.e (s j))).map 1), le_antisymm
    ((S.cls_le (r.mono fun j a => ?_)).trans e'.le) (e.ge.trans (S.cls_le (.of_forall fun j => ?_)))⟩
  · refine (S.e_pi _).trans_le ((Sub.pi_mono fun q => (S.e.apply_symm_apply _).le).trans (pi_iSup_map_le_of_blockElementary fun q _ =>
      le_trans (le_of_eq ?_) (a (1, _) ⟨rfl, fun n => if n = d j q then 1 else 0, rfl⟩)))
    rw [rnR, (S.a j).one]; congr 1
    ext ⟨u, p⟩ ⟨v, p'⟩
    by_cases e₁ : u = v <;> by_cases e₂ : p = q <;> simp [blE, diagonal_apply, one_apply, (i j).eq_iff, e₁, e₂, eq_comm (a := q)]
  · exact ((le_pi_blockProjection _).trans (Sub.pi_mono fun q => (le_iSup_of_le () (Sub.map_one _).ge).trans (S.e.apply_symm_apply _).ge)).trans (S.e_pi _).ge
theorem copy_of_transitive {x : S.X (ι.mul ν)} {d : ∀ j, ν.ι j → ℕ} (Γ : ∀ j, Subgroup (Equiv.Perm (ν.ι j))) (i : ∀ j, Function.Injective (d j))
    (tr : ∀ j q q', ∃ g ∈ Γ j, g q = q') (h : S.gr (ι := ι.mul ν) (fun j a => d j a.2) 1 x = x)
    (f : ∀ g : ∀ j, Γ j, S.op (ι := ι.mul ν) (κ := ι.mul ν) (fun j => mx _ fun a => (a.1, (g j).1 a.2)) x = x) : ∃ y, x = S.cp 1 y :=
  fil_of_range cpN_inf fun c => by
    obtain ⟨t, e⟩ := pi_rep i h c
    obtain ⟨p, l, k⟩ := near_fixed (𝒰 := b.U) (T := MeanLengthFamily ν.ι (S.T ι)) (Γ := fun j => Γ j) (fun j => ((mass_eq (S.piV ι ν j)).symm.trans S.mass_T).le)
      (fun j g => ⟨⟨fun z q => z (g.1⁻¹ q), fun _ _ l _ => l _⟩, fun z => congrArg (fun a => (weightAux (ν.ι j)).1 * a)
        (Equiv.sum_comp g.1⁻¹ fun q => val (z q)), rfl⟩) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) t fun g => by
      have q : S.AsymptoticMatrixCondition (ι := ι.mul ν) (κ := ι.mul ν) fun j => mx _ fun a => (a.1, (g j).1 a.2) :=
        AsymptoticMatrixCondition.equiv (ι := ι.mul ν) (κ := ι.mul ν) fun j => (Equiv.refl _).prodCongr (g j).1
      have := (S.U _).tendsto_d1 (fun j => (S.piV ι ν j).f fun q => t j ((g j).1⁻¹ q)) fun j => (S.piV ι ν j).f (t j)
      rw [e, show (S.U _).cls _ = x.step c from (eq_of_le_of_val_le ?_ ?_).symm, d1_self] at this
      · exact this.congr fun j => valuation_dist_map_eq S.pi_inf _ _
      · refine (congrArg (Fil.step · c) (f g)).ge.trans ((S.op_step q x e).trans_le (S.cls_le (.of_forall fun j => ?_)))
        refine (S.e_mp _ _).trans_le (le_trans ?_ (S.e_pi _).ge)
        refine (congrArg (Sub.map _) (S.e_pi _)).trans_le (pi_map_pi fun q' q => ?_)
        by_cases n : q' = (g j).1 q
        · refine le_of_eq ((congrArg (Sub.map · _) ?_).trans ((Sub.map_one _).trans (by simp [n])))
          ext; simp [mx, n, one_apply]
        · refine le_trans (le_of_eq ((congrArg (Sub.map · _) ?_).trans (Sub.map_zero_matrix _))) bot_le
          ext; simp [mx, n]
      · rw [← e, (S.U _).val_cls, (S.U _).val_cls]
        exact (congrArg _ (funext fun j => (LengthPreservingMonotoneMap.hv _ _).trans (Eq.trans (congrArg (fun a => (weightAux (ν.ι j)).1 * a)
          (Equiv.sum_comp (g j).1⁻¹ fun q => val (t j q))) (LengthPreservingMonotoneMap.hv (S.piV ι ν j) (t j)).symm))).le
    refine ⟨(S.U ι).cls fun j => p j (Classical.arbitrary _), (ultraproductMap_class _ _ _ _).trans (Eq.trans (eq_of_d1 (tendsto_nhds_unique
      ((S.U _).tendsto_d1 _ _) (l.congr fun j => (valuation_dist_map_eq S.pi_inf _ _).symm.trans (congrArg (ValLat.d1 · _) (S.ext' ?_))))) e)⟩
    refine (S.e_pi _).trans (Eq.trans (congrArg _ (funext fun q => congrArg _ ?_)) (S.embed_copies_one_eq_pi _).symm)
    obtain ⟨g, m, rfl⟩ := tr j (Classical.arbitrary _) q
    exact (congrFun (k j ⟨g, m⟩) _).symm.trans (congrArg (p j) (g.symm_apply_apply _))
end UltrafilterModuleSystem
open UltrafilterModuleSystem in
theorem mapsIntoStatement_holds : ModuleSystemIntoStatement := fun b R G _ _ S =>
  { mono := fun _ _ _ _ => Into.sp
    one := fun g _ x q => into_one g q x
    eq := fun _ _ _ _ _ h => h.eq
    tn := fun _ _ _ ρ ρ' h => h.tn ρ ρ'
    into_of_tensor := fun _ _ _ => Into.into_of_tensor
    box := fun _ _ _ _ _ => Into.box
    closed := into_closed
    slow := fun 𝒱 _ _ => into_slow 𝒱
    sup := fun _ _ _ _ => Into.sup
    conj := fun _ g g' _ _ _ _ => Into.conj g g'
    gr := fun _ d d' _ _ h => h.gr d d'
    stab := fun Γ _ => into_stab Γ
    alg := fun 𝒜 _ => into_alg 𝒜
    split := fun _ => split_iff
    cpinv := fun _ => cpinv
    copy_of_transitive := fun _ _ => copy_of_transitive
    sat := fun {ι ι' κ} C _ A B B' d ρ y y' P _ hP h => by
      replace h := fun k c => (hP _ c).1 (h k c)
      choose s e using fun q : ℚ => (S.U ι).surj (y.step q)
      choose s' e' using fun q : ℚ => (S.U ι').surj (y'.step q)
      have st : ∀ (k : ℕ → ℕ) (c : ∀ j, C (k j) j) q, S.AsymptoticMatrixCondition (fun j => A _ j (c j)) → S.AsymptoticMatrixCondition (fun j => B _ j (c j)) → S.AsymptoticMatrixCondition (fun j => B' _ j (c j)) →
          Tendsto (fun j => ValLat.d1 (S.mp (A _ j (c j)) ((S.grV κ j (d _ j (c j)) (ρ _ j (c j))).f (S.mp (B _ j (c j)) (s q j))))
            (S.mp (B' _ j (c j)) (s' q j))) b.U (𝓝 (ValLat.d1 ((S.op (fun j => A _ j (c j)) (S.gr (fun j => d _ j (c j)) (fun j => ρ _ j (c j))
              (S.op (fun j => B _ j (c j)) y))).step q) ((S.op (fun j => B' _ j (c j)) y').step q))) := fun k c q a a' a'' => by
        rw [S.op_step a _ (S.gr_step _ _ _ (S.op_step a' y (e q)).symm).symm, S.op_step a'' _ (e' q)]
        exact (S.U κ).tendsto_d1 _ _
      filter_upwards [slow_lim (fun k j c => (card (κ.ι j) + card (κ.ι j) - 2 * S.rk (A k j c)) / card (κ.ι j)) fun k c => (h k c).1,
        slow_lim (fun k j c => (card (ι.ι j) + card (κ.ι j) - 2 * S.rk (B k j c)) / card (ι.ι j)) fun k c => (h k c).2.1,
        slow_lim (fun k j c => (card (ι'.ι j) + card (κ.ι j) - 2 * S.rk (B' k j c)) / card (ι'.ι j)) fun k c => (h k c).2.2.1,
        eventually_countable_forall.2 fun q : ℚ => slow_lim (fun k j c => ValLat.d1 (S.mp (A k j c) ((S.grV κ j (d k j c) (ρ k j c)).f
          (S.mp (B k j c) (s q j)))) (S.mp (B' k j c) (s' q j))) fun k c => by
            have := st (fun _ => k) c q (h k c).1 (h k c).2.1 (h k c).2.2.1
            rwa [(h k c).2.2.2, d1_self] at this] with k a a' a'' t c
      exact (hP k c).2 ⟨a c, a' c, a'' c, fil_rat fun q => eq_of_d1 (tendsto_nhds_unique (st k c q (a c) (a' c) (a'' c)) (t q c))⟩ }
end JetModuleSystems
