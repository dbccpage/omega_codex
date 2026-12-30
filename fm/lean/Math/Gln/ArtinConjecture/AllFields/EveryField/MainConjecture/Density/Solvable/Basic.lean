import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Defs
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.PoitouTateDuality
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.MC.ParallelDensity.SahCentralEmbeddingProblem
open ArtinSoluble ArtinSoluble.CA Function

variable {p : ℕ} [Fact p.Prime]

theorem ker_central {G G₀ : Type} [Group G] [Finite G] [Group G₀] (π : G →* G₀) (hG : IsPGroup p G)
    (hk : Nat.card π.ker = p) {x : G} (hx : π x = 1) (g : G) : Commute x g := by
  classical
  have hc := (hG.of_equiv ConjAct.toConjAct).card_modEq_card_fixedPoints π.ker
  have h1 : (1 : π.ker) ∈ MulAction.fixedPoints (ConjAct G) π.ker := fun g => smul_one g
  have hpf : p ∣ Nat.card (MulAction.fixedPoints (ConjAct G) π.ker) := by
    rw [hk] at hc; exact Nat.modEq_zero_iff_dvd.mp (hc.symm.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl))
  have hpos : 0 < Nat.card (MulAction.fixedPoints (ConjAct G) π.ker) := Finite.card_pos_iff.2 ⟨⟨1, h1⟩⟩
  have heq : MulAction.fixedPoints (ConjAct G) π.ker = Set.univ := by
    refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.toFinite _)
    rw [Set.ncard_univ, hk, ← Nat.card_coe_set_eq]
    exact Nat.le_of_dvd hpos hpf
  have m : (⟨x, hx⟩ : π.ker) ∈ MulAction.fixedPoints (ConjAct G) π.ker := heq ▸ Set.mem_univ _
  have := congrArg Subtype.val (m (ConjAct.toConjAct g))
  rw [ConjAct.Subgroup.val_conj_smul, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct] at this
  exact eq_mul_inv_iff_mul_eq.1 this.symm

theorem toZMod_eps_of_dvd {g : 𝔾 p} (h : (p : ℤ_[p]) ∣ (eps p g : ℤ_[p]) - 1) : PadicInt.toZMod (eps p g : ℤ_[p]) = 1 := by
  obtain ⟨c, e⟩ := h
  simpa [sub_eq_zero] using congrArg PadicInt.toZMod e

theorem tate_apply {K : Subgroup (𝔾 p)} (X : Type) [AddCommGroup X] [Module (ZMod p) X] (g : K) (x : Unit → X) :
    ((MatRep.tate (ZMod p) (1 : MatRep K Unit (ZMod p))).tensor X) g x = fun i => PadicInt.toZMod (eps p g : ℤ_[p]) • x i := by
  have e := epsChar_eq (K := K) (A := ZMod p) (R := ZMod p) (by simp) PadicInt.toZMod g
  ext i; simp [MatRep.tensor, matVecLin, mvec, MatRep.tate, MatRep.twist, MatRep.dual, e]

theorem triv_apply {K : Subgroup (𝔾 p)} (g : K) (x : Unit → ZMod p) :
    ((1 : MatRep K Unit (ZMod p)).tensor (ZMod p)) g x = x := by
  ext i; simp [MatRep.tensor, matVecLin, mvec]


theorem kills {D : Setting p} {S : D.K.Lev} (h : ShaVanishes S) {σ : Type} [Fintype σ] {v : σ → Place p}
    (hv : IsReps D.k.toSubgroup S.set v) :
    ArtinAllFields.EF.Sha.Kills S.set v ∅ (MatRep.tate (ZMod p) (1 : MatRep D.k.toSubgroup Unit (ZMod p))) 1 := by
  intro X _ _ y hy hloc
  obtain ⟨χ, hχ⟩ : ∃ χ : D.k.toSubgroup → ZMod p, ∀ g, χ g = PadicInt.toZMod (eps p g : ℤ_[p]) := ⟨_, fun _ => rfl⟩
  have act (g : D.k.toSubgroup) (x : Unit → X) :
      ((MatRep.tate (ZMod p) (1 : MatRep D.k.toSubgroup Unit (ZMod p))).tensor X) g x = fun i => χ g • x i := by
    rw [tate_apply, hχ]
  have cy (a b : D.k.toSubgroup) : y (a * b) () = y a () + χ a • y b () := by
    rw [hy.1.2 a b trivial trivial, act]; rfl
  have χK (g : D.k.toSubgroup) (hg : (g : 𝔾 p) ∈ D.K.K) : χ g = 1 := by rw [hχ]; exact toZMod_eps_of_dvd (D.K.mu _ hg)
  have y1 : y 1 () = 0 := by
    have := cy 1 1
    rw [mul_one, χK 1 (one_mem _), one_smul] at this
    exact left_eq_add.1 this
  have sphericalLocalCompatibility₃ (w : Place p) (hw : w ∈ S.set) (g : D.k.toSubgroup) (hgK : (g : 𝔾 p) ∈ D.K.K) (hgw : (g : 𝔾 p) ∈ w.D) :
      y g () = 0 := by
    obtain ⟨i, hh, hhk, rfl⟩ := hv.surj w hw
    obtain ⟨m, hm⟩ := hloc i (Set.notMem_empty i)
    let h' : D.k.toSubgroup := ⟨hh, hhk⟩
    have hg'D : ((h'⁻¹ * g * h' : D.k.toSubgroup) : 𝔾 p) ∈ (v i).D := Place.mem_D_smul.1 hgw
    have χg' : χ (h'⁻¹ * g * h') = 1 := by
      rw [hχ, Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, Subgroup.coe_inv, map_inv, mul_comm,
        ← mul_assoc, mul_inv_cancel, one_mul, ← hχ, χK g hgK]
    have yg' : y (h'⁻¹ * g * h') () = 0 := by
      rw [hm _ hg'D, act, χg']; simp
    have e : h' * (h'⁻¹ * g * h') = g * h' := by group
    have := cy h' (h'⁻¹ * g * h')
    rw [e, yg', smul_zero, add_zero, cy, χK g hgK, one_smul] at this
    exact add_eq_right.1 this
  have yK (g : D.k.toSubgroup) (hgK : (g : 𝔾 p) ∈ D.K.K) : y g () = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff (ZMod p) (y g ())).1 fun l => ?_
    obtain ⟨η, hη⟩ : ∃ η : D.K.G → ZMod p, ∀ a, η a = l (y ⟨a, D.K_le_k a.2⟩ ()) := ⟨_, fun _ => rfl⟩
    have ηadd (a b : D.K.G) : η (a * b) = η a + η b := by
      have := cy ⟨a, D.K_le_k a.2⟩ ⟨b, D.K_le_k b.2⟩
      rw [χK _ a.2, one_smul] at this
      rw [hη, hη, hη, ← map_add, ← this]; rfl
    let ηh : D.K.G →* Multiplicative (ZMod p) := MonoidHom.mk' (fun a => Multiplicative.ofAdd (η a)) fun a b => by rw [ηadd]; rfl
    have hker : clKer D.K.G S.set ≤ ηh.ker := by
      refine sInf_le ⟨?_, Abelianization.commutator_subset_ker ηh, ⟨1, fun a => ?_⟩, fun w hw a ha => ?_⟩
      · obtain ⟨V, hV⟩ := hy.1.1
        refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
        have hVo : IsOpen ((V : Set (𝔾 p))) := V.isOpen
        have h1 : (Subtype.val ⁻¹' (V : Set (𝔾 p)) : Set D.K.G) ∈ nhds 1 :=
          (hVo.preimage continuous_subtype_val).mem_nhds (by simp)
        refine Filter.mem_of_superset h1 fun a ha => ?_
        rw [SetLike.mem_coe, MonoidHom.mem_ker]
        show Multiplicative.ofAdd (η a) = 1
        have := hV 1 ⟨a, D.K_le_k a.2⟩ trivial trivial ha
        rw [one_mul] at this
        rw [hη, this, y1]; simp
      · rw [MonoidHom.mem_ker, map_pow, pow_one]
        show Multiplicative.ofAdd (p • η a) = 1
        simp
      · rw [MonoidHom.mem_ker]
        show Multiplicative.ofAdd (η a) = 1
        rw [hη, hy.2 w hw ⟨a, D.K_le_k a.2⟩ (Subgroup.mem_subgroupOf.1 ha)]; simp
    have hmem : η ∈ S.homs (ZMod p) := ⟨ηadd, fun a ha => ofAdd_eq_one.1 (hker ha)⟩
    have := h η hmem fun w hw a ha => by
      rw [hη]; rw [sphericalLocalCompatibility₃ w hw _ a.2 ha, map_zero]
    have := congrFun this ⟨g, hgK⟩
    rwa [hη] at this
  obtain ⟨x, hxL, hx⟩ := D.eps_onto (-1)
  let x' : D.k.toSubgroup := ⟨x, D.L₀_le_k hxL⟩
  have χx : χ x' = -1 := by rw [hχ]; simp [x', hx]
  have two : (2 : ZMod p) ≠ 0 := by
    intro e
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast e
    rw [ZMod.natCast_eq_zero_iff] at this
    exact D.K.odd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)
  refine ⟨fun _ => -((2 : ZMod p)⁻¹ • y x' ()), fun g _ => ?_⟩
  funext i
  rw [act, Pi.smul_apply, one_smul]
  show y g i = χ g • -((2 : ZMod p)⁻¹ • y x' ()) - -((2 : ZMod p)⁻¹ • y x' ())
  have hγ : ((g * x' * g⁻¹ * x'⁻¹ : D.k.toSubgroup) : 𝔾 p) ∈ D.K.K := D.Γ_le_K (D.central hxL (D.k_le_F g.2))
  have e1 : g * x' = (g * x' * g⁻¹ * x'⁻¹) * (x' * g) := by group
  have := cy (g * x' * g⁻¹ * x'⁻¹) (x' * g)
  rw [← e1, yK _ hγ, χK _ hγ, zero_add, one_smul, cy g x', cy x' g, χx] at this
  have h2 : (2 : ZMod p) • y g () = y x' () - χ g • y x' () := by
    linear_combination (norm := module) this
  calc y g i = y g () := rfl
    _ = ((2 : ZMod p)⁻¹ * 2) • y g () := by rw [inv_mul_cancel₀ two, one_smul]
    _ = (2 : ZMod p)⁻¹ • (y x' () - χ g • y x' ()) := by rw [mul_smul, h2]
    _ = _ := by module

theorem solves_of_kills {K : LimitField p} {T : Set (Place p)} (hK : TotallyComplex K.toSubgroup) (hT : IsLevel K.toSubgroup T)
    (kill : ∀ (n : ℕ) (v : Fin n → Place p), IsReps K.toSubgroup T v →
      ArtinAllFields.EF.Sha.Kills T v ∅ (MatRep.tate (ZMod p) (1 : MatRep K.toSubgroup Unit (ZMod p))) 1) :
    Solves K.toSubgroup T := by
  classical
  intro G G₀ _ _ _ π hG hπ hk f hf hloc
  obtain ⟨n, v, hv⟩ := hT.toIsPrimeSet.exists_reps
  have hcyc : IsCyclic π.ker := isCyclic_of_prime_card hk
  obtain ⟨φ⟩ : Nonempty (Multiplicative (ZMod p) ≃* π.ker) := by
    have e := zmodCyclicMulEquiv hcyc
    rw [hk] at e
    exact ⟨e⟩
  obtain ⟨ι, hι⟩ : ∃ ι : ZMod p → G, ∀ a, ι a = (φ (Multiplicative.ofAdd a) : G) := ⟨_, fun _ => rfl⟩
  have ιadd (a b : ZMod p) : ι (a + b) = ι a * ι b := by simp [hι, ofAdd_add]
  have ι0 : ι 0 = 1 := by simp [hι]
  have ιneg (a : ZMod p) : ι (-a) = (ι a)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← ιadd, neg_add_cancel, ι0])
  have ιπ (a : ZMod p) : π (ι a) = 1 := by rw [hι]; exact (φ (Multiplicative.ofAdd a)).2
  have ιinj : Injective ι := fun a b e => by
    rw [hι, hι] at e
    exact Multiplicative.ofAdd.injective (φ.injective (Subtype.ext e))
  have ιker (x : G) (h : π x = 1) : ∃ a, ι a = x := ⟨Multiplicative.toAdd (φ.symm ⟨x, h⟩), by simp [hι]⟩
  have ιc (a : ZMod p) (g : G) : Commute (ι a) g := ker_central π hG hk (ιπ a) g
  obtain ⟨E, ιE⟩ : ∃ E : G → ZMod p, ∀ x, π x = 1 → ι (E x) = x :=
    ⟨fun x => if h : π x = 1 then (ιker x h).choose else 0, fun x h => by simp only [dif_pos h]; exact (ιker x h).choose_spec⟩
  obtain ⟨s, hs, s1⟩ : ∃ s : G₀ → G, (∀ y, π (s y) = y) ∧ s 1 = 1 :=
    ⟨fun y => if y = 1 then 1 else surjInv hπ y, fun y => by by_cases h : y = 1 <;> simp [h, surjInv_eq hπ], by simp⟩
  let F : K.toSubgroup →* G₀ := MonoidHom.mk' (fun a => f a) fun a b => hf.mul a a.2 b b.2
  have hF (a : K.toSubgroup) : F a = f a := rfl
  obtain ⟨α, hα⟩ : ∃ α : K.toSubgroup → K.toSubgroup → G, ∀ a b, α a b = s (F a) * s (F b) * (s (F (a * b)))⁻¹ :=
    ⟨_, fun _ _ => rfl⟩
  have key (a b) : s (F a) * s (F b) = α a b * s (F (a * b)) := by rw [hα]; group
  have απ (a b) : π (α a b) = 1 := by simp [hα, hs]
  have αc (a b) (g : G) : Commute (α a b) g := by rw [← ιE _ (απ a b)]; exact ιc _ g
  choose L hL hLπ using hloc
  obtain ⟨β, hβ⟩ : ∃ β : Fin n → K.toSubgroup → G, ∀ i a, β i a = s (F a) * (L (v i) (hv.mem i) a)⁻¹ := ⟨_, fun _ _ => rfl⟩
  have βπ (i) (a : K.toSubgroup) (ha : (a : 𝔾 p) ∈ (v i).D) : π (β i a) = 1 := by
    rw [hβ, map_mul, map_inv, hs, hLπ _ _ a ⟨ha, a.2⟩, hF, mul_inv_cancel]
  have βc (i) (a : K.toSubgroup) (ha : (a : 𝔾 p) ∈ (v i).D) (g : G) : Commute (β i a) g := by
    rw [← ιE _ (βπ i a ha)]; exact ιc _ g
  have sβ (i) (a : K.toSubgroup) : s (F a) = β i a * L (v i) (hv.mem i) a := by rw [hβ, inv_mul_cancel_right]
  obtain ⟨c, hc⟩ : ∃ c : K.toSubgroup → K.toSubgroup → Unit → ZMod p, ∀ a b u, c a b u = E (α a b) := ⟨fun a b _ => E (α a b), fun _ _ _ => rfl⟩
  have ιc' (a b u) : ι (c a b u) = α a b := by rw [hc]; exact ιE _ (απ a b)
  obtain ⟨t, ht⟩ : ∃ t : Fin n → K.toSubgroup → Unit → ZMod p, ∀ i a u, t i a u = E (β i a) := ⟨fun i a _ => E (β i a), fun _ _ _ => rfl⟩
  have ιt (i) (a : K.toSubgroup) (ha : (a : 𝔾 p) ∈ (v i).D) (u) : ι (t i a u) = β i a := by rw [ht]; exact ιE _ (βπ i a ha)
  have lcF : IsLocallyConstant fun a : K.toSubgroup => F a := hf.lc
  have hobs : ArtinAllFields.EF.Sha.IsLocallyTrivialisedCocycle T v ∅ ((1 : MatRep K.toSubgroup Unit (ZMod p)).tensor (ZMod p)) c t (fun _ => 0) (fun _ => 0) := by
    refine ⟨?_, fun a b d => ?_, fun a b j hj => ?_, fun i => ?_, fun i => Or.inl fun a b ha hb => ?_⟩
    · refine IsCont.of_isLocallyConstant ?_
      have e : (fun g : K.toSubgroup × K.toSubgroup => c g.1 g.2) =
          fun g => (fun x yz => fun _ : Unit => E (s x * s yz.1 * (s yz.2)⁻¹)) (F g.1) (F g.2, F (g.1 * g.2)) := by
        funext g u; rw [hc, hα]
      rw [e]
      have l1 : IsLocallyConstant fun g : K.toSubgroup × K.toSubgroup => F g.1 := lcF.comp_continuous (f := fun g : K.toSubgroup × K.toSubgroup => g.1) continuous_fst
      have l2 : IsLocallyConstant fun g : K.toSubgroup × K.toSubgroup => F g.2 := lcF.comp_continuous (f := fun g : K.toSubgroup × K.toSubgroup => g.2) continuous_snd
      have l3 : IsLocallyConstant fun g : K.toSubgroup × K.toSubgroup => F (g.1 * g.2) :=
        lcF.comp_continuous (f := fun g : K.toSubgroup × K.toSubgroup => g.1 * g.2) (continuous_fst.mul continuous_snd)
      exact l1.comp₂ (l2.comp₂ l3 Prod.mk) fun x yz => fun _ : Unit => E (s x * s yz.1 * (s yz.2)⁻¹)
    · rw [triv_apply]
      funext u
      apply ιinj
      rw [Pi.add_apply, Pi.add_apply, ιadd, ιadd, ιc', ιc', ιc', ιc']
      apply mul_right_cancel (b := s (F (a * b * d)))
      calc α (a * b) d * α a b * s (F (a * b * d)) = α a b * (α (a * b) d * s (F (a * b * d))) := by
            rw [(αc (a * b) d (α a b)).eq, mul_assoc (α a b)]
        _ = α a b * s (F (a * b)) * s (F d) := by rw [mul_assoc (α a b) (s (F (a * b))) (s (F d)), key (a * b) d]
        _ = s (F a) * s (F b) * s (F d) := by rw [← key a b]
        _ = s (F a) * (α b d * s (F (b * d))) := by rw [← key b d, mul_assoc (s (F a))]
        _ = α b d * (s (F a) * s (F (b * d))) := by rw [← mul_assoc (s (F a)), ← (αc b d (s (F a))).eq, mul_assoc (α b d)]
        _ = α b d * α a (b * d) * s (F (a * (b * d))) := by rw [key a (b * d), mul_assoc (α b d)]
        _ = α b d * α a (b * d) * s (F (a * b * d)) := by rw [mul_assoc a b d]
    · obtain ⟨w, hw, hjI⟩ := hj
      have Fj : F j = 1 := hf.unr w hw j ⟨hjI, j.2⟩
      constructor <;> funext u <;> simp only [hc, hα, map_mul, Fj, mul_one]
    · refine IsCont.of_isLocallyConstant ?_
      have e : (fun g : LocalPair.LG K (v i) => t i (LocalPair.incl (v i) g)) =
          fun g => (fun x y => fun _ : Unit => E (s x * y⁻¹)) (F (LocalPair.incl (v i) g)) (L (v i) (hv.mem i) g) := by
        funext g u; rw [ht, hβ]; rfl
      rw [e]
      have l1 : IsLocallyConstant fun g : LocalPair.LG K (v i) => F (LocalPair.incl (v i) g) :=
        lcF.comp_continuous (f := fun g : LocalPair.LG K (v i) => LocalPair.incl (v i) g) (continuous_subtype_val.subtype_mk _)
      exact l1.comp₂ (hL (v i) (hv.mem i)).lc fun x y => fun _ : Unit => E (s x * y⁻¹)
    · rw [triv_apply]
      funext u
      apply ιinj
      rw [Pi.add_apply, Pi.sub_apply, sub_eq_add_neg, ιadd, ιadd, ιneg, ιc', ιt i b hb, ιt i (a * b) (mul_mem ha hb), ιt i a ha]
      have lm := (hL (v i) (hv.mem i)).mul a ⟨ha, a.2⟩ b ⟨hb, b.2⟩
      have sa := sβ i a
      have sb := sβ i b
      have sab := sβ i (a * b)
      set l := L (v i) (hv.mem i)
      rw [Subgroup.coe_mul, lm] at sab
      calc α a b = s (F a) * s (F b) * (s (F (a * b)))⁻¹ := hα a b
        _ = β i a * l a * (β i b * l b) * (β i (a * b) * (l a * l b))⁻¹ := by rw [sa, sb, sab]
        _ = β i a * (l a * β i b) * l b * (l b)⁻¹ * (l a)⁻¹ * (β i (a * b))⁻¹ := by group
        _ = β i a * (β i b * l a) * l b * (l b)⁻¹ * (l a)⁻¹ * (β i (a * b))⁻¹ := by rw [← (βc i b hb (l a)).eq]
        _ = β i a * (β i b * (β i (a * b))⁻¹) := by group
        _ = β i b * (β i (a * b))⁻¹ * β i a := (βc i a ha _).eq
  have hρ : MatRep.IsRep (ZMod p) (1 : MatRep K.toSubgroup Unit (ZMod p)) T :=
    ⟨by simp, fun i j => by simp only [MonoidHom.one_apply]; exact IsCont.const _, fun g _ => rfl⟩
  have : IsCNL (ZMod p) := {}
  obtain ⟨u, m, hsol⟩ := ArtinAllFields.EF.Sha.IsLocallyTrivialisedCocycle.solve hK hT hv hρ (kill n v hv) hobs
  have relU (a b : K.toSubgroup) : α a b = ι (u b () - u (a * b) () + u a ()) := by
    have := congrFun (hsol.rel a b) ()
    rw [one_smul, triv_apply] at this
    rw [← ιc' a b (), this]; rfl
  have U1 : u 1 () = 0 := by
    have := relU 1 1
    rw [hα, mul_one, map_one, s1, mul_one, inv_one, mul_one, sub_self, zero_add, ← ι0] at this
    exact (ιinj this).symm
  have lcU : IsLocallyConstant fun a : K.toSubgroup => u a () := by
    obtain ⟨N, -, -, hN⟩ := hsol.cont
    have jac : Ring.jacobson (ZMod p) = ⊥ := by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.maximalIdeal_eq_bot]
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    filter_upwards [hN 1 x] with y hy
    rw [jac, pow_one, Submodule.bot_smul, Submodule.mem_bot] at hy
    exact sub_eq_zero.1 (congrFun hy ())
  refine ⟨fun g => if hg : g ∈ K.toSubgroup then s (f g) * ι (-(u ⟨g, hg⟩ ())) else 1,
    ⟨fun g hg h hh => ?_, ?_, fun w hw g hg => ?_⟩, fun g hg => ?_⟩
  · rw [dif_pos (mul_mem hg hh), dif_pos hg, dif_pos hh]
    have ha : f g = F ⟨g, hg⟩ := rfl
    have hb : f h = F ⟨h, hh⟩ := rfl
    have hab : f (g * h) = F (⟨g, hg⟩ * ⟨h, hh⟩) := rfl
    have hu : u ⟨g * h, mul_mem hg hh⟩ = u (⟨g, hg⟩ * ⟨h, hh⟩) := rfl
    rw [ha, hb, hab, hu]
    generalize (⟨g, hg⟩ : K.toSubgroup) = a
    generalize (⟨h, hh⟩ : K.toSubgroup) = b
    symm
    calc s (F a) * ι (-u a ()) * (s (F b) * ι (-u b ())) = s (F a) * (ι (-u a ()) * s (F b)) * ι (-u b ()) := by group
      _ = s (F a) * (s (F b) * ι (-u a ())) * ι (-u b ()) := by rw [(ιc _ _).eq]
      _ = s (F a) * s (F b) * (ι (-u a ()) * ι (-u b ())) := by group
      _ = ι (u b () - u (a * b) () + u a ()) * s (F (a * b)) * (ι (-u a ()) * ι (-u b ())) := by rw [key, relU]
      _ = s (F (a * b)) * (ι (u b () - u (a * b) () + u a ()) * (ι (-u a ()) * ι (-u b ()))) := by
          rw [(ιc _ _).eq, mul_assoc]
      _ = s (F (a * b)) * ι (-u (a * b) ()) := by rw [← ιadd, ← ιadd]; congr 2; ring
  · have e : (fun g : K.toSubgroup => if hg : (g : 𝔾 p) ∈ K.toSubgroup then s (f g) * ι (-(u ⟨g, hg⟩ ())) else 1) =
        fun g => (fun x y => s x * ι (-y)) (F g) (u g ()) := by
      funext g; rw [dif_pos g.2]; rfl
    rw [e]
    exact hf.lc.comp₂ lcU fun x y => s x * ι (-y)
  · simp only [dif_pos (show g ∈ (K : Subgroup (𝔾 p)) from hg.2)]
    rw [hf.unr w hw g hg, s1, one_mul]
    have := hsol.unr 1 ⟨g, hg.2⟩ ⟨w, hw, hg.1⟩
    rw [one_mul] at this
    rw [this, U1, neg_zero, ι0]
  · simp only [dif_pos hg]
    rw [map_mul, hs, ιπ, mul_one]

theorem solves {D : Setting p} {S : D.K.Lev} (h : ShaVanishes S) (st : IsStable D.F S.set) : Solves D.k.toSubgroup S.set := by
  have hT : IsLevel D.k.toSubgroup S.set :=
    ⟨⟨fun g hg w hw => st g (D.k_le_F hg) w hw, S.isLevel.finite⟩, S.isLevel.pPlaces_subset⟩
  exact solves_of_kills D.complex_k hT fun n v hv => kills h hv

end ArtinAllFields.EF.MC.ParallelDensity.SahCentralEmbeddingProblem
