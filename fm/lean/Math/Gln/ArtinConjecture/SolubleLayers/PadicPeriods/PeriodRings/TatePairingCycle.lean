import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.IwasawaFunctions
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.FiniteGeneration
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.PairingComparison

noncomputable section
namespace ArtinSoluble.P.TatePairingIwasawaCycle
open Filter Topology DeRhamPeriods₂
open PadicHodge (Qp Γ epsL)
variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (Γ p)} {T σ : Type} [Fintype σ] {χ : Γ p → (Qp p)ˣ} {π : Γ p → σ → ℤ_[p]}

theorem inv_mem (E : Chart H) {κ : T → Γ p → Γ p → Qp p} (h : ∀ t, κ t ∈ Two H) (N : AddSubgroup (T → Qp p))
    (cl : IsClosed (N : Set (T → Qp p))) (m : ∀ a ∈ H, ∀ b ∈ H, (κ · a b) ∈ N) : (fun t => E.inv (κ t)) ∈ N := by
  let M : Submodule ℤ_[p] (T → Qp p) := ⟨N.toAddSubmonoid, fun a x h => PadicInt.denseRange_natCast.induction_on a
    (cl.preimage (continuous_pi fun t => (isometry_padicInt_embedding.continuous.mul continuous_const).congr fun a => (Algebra.smul_def a (x t)).symm))
    fun n => by rw [Nat.cast_smul_eq_nsmul]; exact N.nsmul_mem h n⟩
  have : ∀ I : Finset T, ∃ n ∈ N, ∀ t : I, E.inv (κ t) = n t := fun I => by
    let c : LocalPair.LG E.K E.w → LocalPair.LG E.K E.w → I → Qp p := fun a b t => κ t (E.e a) (E.e b)
    have two : LocalPair.IsTwo ℤ_[p] c := ⟨PadicInt.p_nonunit, IsCont.pi fun t : I => (h t).1.comp (E.e.continuous.prodMap E.e.continuous),
      fun a b d => funext fun t => by
        have := (h t).2 (E.e a) (E.e b) (E.e d)
        rw [E.eps, ← Algebra.smul_def] at this
        simpa [c, LocalPair.epsA_eq_map_eps PadicInt.p_nonunit (.id ℤ_[p])] using this⟩
    obtain ⟨y, e, -⟩ := two.inv_spec
    obtain ⟨n, hn, k⟩ : y.1 ∈ M.map (LinearMap.funLeft ℤ_[p] (Qp p) (Subtype.val : I → T)) :=
      Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; exact ⟨_, m _ (E.e x.1).2 _ (E.e x.2).2, rfl⟩) y.2
    exact ⟨n, hn, fun t => (E.inv_eq (h t)).trans ((E.isC2_of_mem_two (h t)).localInvariantCoeff_eq_inv.trans ((two.inv_map (.proj t)).trans (congrFun (k.trans e) t).symm))⟩
  choose n hn e using this
  exact cl.mem_of_tendsto (b := atTop) (tendsto_pi_nhds.2 fun t => tendsto_const_nhds.congr'
    ((eventually_ge_atTop {t}).mono fun I l => e I ⟨t, l (by simp)⟩)) (.of_forall hn)

theorem char_along (hπ : IsHom H π) (ξ : Chars p σ) : IsChar H (along π ξ) :=
  ⟨fun a ha b hb => by simp [along, hπ.1 a ha b hb], (cont ξ).comp_continuousOn hπ.2⟩

theorem hom_neg (hπ : IsHom H π) : IsHom H (-π) := ⟨fun a ha b hb => by simp [hπ.1 a ha b hb, add_comm], hπ.2.neg⟩

theorem cyclotomic_div_mul_along_neg (ξ : Chars p σ) : epsL / χ * along (-π) ξ = epsL / (χ * along π ξ) := by
  rw [← div_div, div_eq_mul_inv (epsL / χ)]; exact congrArg _ (funext fun g => map_inv ξ _)

theorem family_mem {h : Chars p σ → Γ p → Qp p} (hh : IsFamily H π (ofChar χ) h) (ξ) : h ξ ∈ Z1 H (ofChar (χ * along π ξ)) := by
  convert hh.1 ξ using 2; ext; simp [twist, ofChar_apply, mul_comm]

theorem exists_cycle (E : Chart H) (hχ : IsChar H χ) (hπ : IsHom H π) {h : Chars p σ → Γ p → Qp p} (hh : IsFamily H π (ofChar χ) h) (u : ℤ_[p]) :
    ∃ (n : ℕ) (γ : Fin n → H) (a : Fin n → Chars p σ → Qp p), (∀ i, IsIwasawa (a i)) ∧
      ∀ ξ, ∀ c ∈ Z1 H (ofChar (epsL / (χ * along π ξ))), ∑ i, a i ξ * c (γ i) = zq u * E.inv (cupRight (h ξ) c) := by
  have o := E.isOpen
  obtain ⟨F, _, hF⟩ := (continuousOnInFiniteExtension_char o hχ).field
  have univ {X G Y : Type} (P : X → (G → Y) → Prop) : ∃ (T : Type) (ξ : T → X) (c : G → T → Y), (∀ t, P (ξ t) (c · t)) ∧
      ∀ x k, P x k → ∃ t, ξ t = x ∧ (c · t) = k :=
    ⟨Σ x, Subtype (P x), Sigma.fst, fun g t => t.2.1 g, fun t => t.2.2, fun x k m => ⟨⟨x, k, m⟩, rfl, rfl⟩⟩
  obtain ⟨T, ξ, c, z, all⟩ := univ fun (x : Chars p σ) (k : Γ p → Qp p) => k ∈ Z1 H (ofChar (epsL / (χ * along π x)))
  obtain ⟨_, alg⟩ : ∃ _ : Algebra (Chars p σ → Qp p) (T → Qp p), ∀ (a : Chars p σ → Qp p) t, algebraMap _ (T → Qp p) a t = a (ξ t) :=
    ⟨(RingHom.pi fun t => Pi.evalRingHom (fun _ : Chars p σ => Qp p) (ξ t)).toAlgebra, fun _ _ => rfl⟩
  have sm : ∀ (a : Chars p σ → Qp p) (x : T → Qp p) t, (a • x) t = a (ξ t) * x t := fun a x t => by rw [Algebra.smul_def, Pi.mul_apply, alg]
  have : CompactSpace (Lam σ F) := (isCompact_iff_compactSpace (s := (Lam σ F : Set (Chars p σ → Qp p)))).1 (lam_spec σ F).1
  have : ContinuousSMul (Lam σ F) (T → Qp p) := ⟨continuous_pi fun t =>
    (((continuous_apply (ξ t)).comp continuous_fst.subtype_val).mul ((continuous_apply t).comp continuous_snd)).congr fun x => (sm x.1 x.2 t).symm⟩
  have fg : ∀ {χ} {π : Γ p → σ → ℤ_[p]} (c : Γ p → T → Qp p), IsChar H χ → IsHom H π → (∀ g ∈ H, (χ g : Qp p) ∈ F) →
      (∀ t, (c · t) ∈ Z1 H (ofChar (χ * along π (ξ t)))) → (Submodule.span (Lam σ F) (c '' H)).FG := fun {χ π} c hχ hπ hF z =>
    fg_span o (fun t => char_mul hχ (char_along hπ (ξ t)))
      (fun g hg => ⟨⟨_, mul_mem (const_mem (hF g hg) (PadicPeriodWeights.norm_eq hχ o hg).le) (char_mem (π g))⟩, alg _⟩)
      ((ev_nr o (ch_of_isChar hχ)).mono fun g h t => near_mul ((nr_iff.1 h).trans Log.norm_p_lt) (near _ _)) z
  have f := (fg (fun g t => h (ξ t) g) hχ hπ hF fun t => family_mem hh _).mul (fg c (char_div PadicPeriodWeights.isChar_eps hχ) (hom_neg hπ)
    (fun g hg => by rw [Pi.div_apply, Units.val_div_eq_div_val]; exact div_mem (F.algebraMap_mem ((cyclotomicCharacter (Qp p) p g.toRingEquiv).1 : ℚ_[p])) (hF g hg)) (by simpa only [cyclotomic_div_mul_along_neg] using z))
  rw [Submodule.span_mul_span] at f
  generalize hN : Submodule.span (Lam σ F) (M := T → Qp p) _ = N at f
  have gen : ∀ a ∈ H, ∀ b ∈ H, (fun t => h (ξ t) a) * c b ∈ N := fun a ha b hb =>
    hN ▸ Submodule.subset_span (Set.mul_mem_mul ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
  have m := inv_mem E (fun t => cup_mem o (char_mul hχ (char_along hπ (ξ t))) (z t) (family_mem hh _)) N.toAddSubgroup
    (N.isCompact_of_fg f).isClosed fun a ha b hb => by
      simp only [cupRight_apply, sub_mul]; exact N.sub_mem (gen _ (H.mul_mem ha hb) a ha) (gen a ha a ha)
  rw [Submodule.mem_toAddSubgroup, ← hN] at m
  let V := Submodule.span (IwasawaFunctionRing p σ) (Set.range fun g : H => c g)
  have : (fun t => E.inv (cupRight (h (ξ t)) (c · t))) ∈ V := by
    refine Submodule.span_induction (p := fun x _ => x ∈ V) ?_ V.zero_mem (fun _ _ _ _ => V.add_mem) (fun (a : Lam σ F) x _ => V.smul_mem ⟨a.1, iwasawa_of_mem a.2⟩) m
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    convert V.smul_mem ⟨_, hh.2 a ha .id⟩ (Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩) using 1
    exact funext fun t => (sm (h · a) (c b) t).symm
  obtain ⟨n, a, x, e⟩ := Submodule.mem_span_set'.1 (V.smul_mem
    ⟨fun _ => zq u, iwasawa_of_mem (const_mem (F.algebraMap_mem u) ((norm_padicInt_embedding₂ u).trans_le u.2))⟩ this)
  choose γ hγ using fun i => (x i).2
  refine ⟨n, γ, fun i => a i, fun i => (a i).2, fun y k m => ?_⟩
  obtain ⟨t, rfl, rfl⟩ := all y k m
  simpa only [Finset.sum_apply, Subring.smul_def, sm, ← hγ] using congrFun e t

theorem cobd_pair (E : Chart H) (hχ : IsChar H χ) {h} (hh : h ∈ Z1 H (ofChar χ)) :
    (fun g => ((epsL / χ : Γ p → (Qp p)ˣ) g : Qp p) - 1) ∈ Z1 H (ofChar (epsL / χ)) ∧
      E.inv (cupRight h fun g => ((epsL / χ : Γ p → (Qp p)ˣ) g : Qp p) - 1) = 0 := by
  have ch := char_div PadicPeriodWeights.isChar_eps hχ
  refine (and_iff_left_of_imp fun z => E.inv_cobd (cup_mem E.isOpen hχ z hh) (continuousOnInFiniteExtension_cocycle E.isOpen hχ hh) fun a ha b hb => ?_).2
    (mem_cocycles_ofChar_iff.2 ⟨fun a ha b hb => by rw [ch.1 a ha b hb, Units.val_mul]; ring, ch.2.sub continuousOn_const⟩)
  rw [cupRight_apply, (mem_cocycles_ofChar_iff.1 hh).1 a ha b hb, Pi.div_apply, Units.val_div_eq_div_val]; field_simp; ring

end ArtinSoluble.P.TatePairingIwasawaCycle
