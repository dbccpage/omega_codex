import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.ThomClass
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped Classical TensorProduct
open ArtinSoluble.Z.K hiding ExactAt cob
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃
open Ch Ch.Fn MulAction
variable {p n : ℕ} [Fact p.Prime] {Γ Q I V Y 𝒜 𝒜' M : Type} [Group Γ] [Group Q] [AddCommGroup M] [TopologicalSpace Y] [MulAction Γ Y] [MulAction Γ 𝒜'] {𝔉 : Fib Γ I}

theorem sum_semilinear (v : 𝔉.Valid) {π π' : I → I} {q q' : Γ → Γ} (h : ∀ γ i, π (𝔉.act γ i) = 𝔉.act (q γ) (π i)) (h' : ∀ γ i, π' (𝔉.act γ i) = 𝔉.act (q' γ) (π' i))
    (l : ∀ i, π' (π i) = i) (r : ∀ i, π (π' i) = i) (g : List I → M) (inv : ∀ γ t, g (List.map (𝔉.act γ) t) = g t) : 𝔉.sum (fun t => g (t.map π)) = 𝔉.sum g := by
  refine finsum_eq_of_bijective (Quot.map (List.map π) fun _ _ ⟨γ, e⟩ => ⟨q γ, by simp [← e, h]⟩)
    (bijective_iff_has_inverse.2 ⟨Quot.map (List.map π') fun _ _ ⟨γ, e⟩ => ⟨q' γ, by simp [← e, h']⟩,
      Quot.ind fun _ => by simp [Quot.map, comp_def, l], Quot.ind fun _ => by simp [Quot.map, comp_def, r]⟩) fun o => ?_
  conv_rhs => rw [← Quot.out_eq o]
  obtain ⟨γ, e⟩ := (orb_eq v).1 (Quot.out_eq (Quot.mk _ (o.out.map π)))
  exact (congrArg g e).symm.trans (inv ..)

variable {k : Y → 𝒜'} (ov : PoincareDuality₃.Over 𝔉 k) (cp : ∀ y, IsCompact (k ⁻¹' {k y})) {α : Γ →* Equiv.Perm 𝒜} {good : Set 𝒜} {f : List 𝒜 → List I → ℤ}
  (hf : 𝔉.IsFam n α good f) (st : ∀ r : 𝒜', ∃ a ∈ good, stabilizer Γ r = stab α [a]) {ℓ : V → Y → 𝒜} (lc : ∀ v, IsLocallyConstant (ℓ v)) (mem : ∀ v y, ℓ v y ∈ good)
  (eqv : ∀ γ v y, ℓ v (γ • y) = α γ (ℓ v y))
include ov cp hf st lc mem eqv

theorem isCh_map_labels_smul {R : Type} [Field R] {ρ : Representation R Γ (Y → R)} (hρ : ∀ γ a y, ρ γ a y = a (γ⁻¹ • y)) (s : List V) (a : R) :
    IsCh 𝔉 ρ (OrientedSphereDiagram.schwartzFunctions₃ _ Y) (n + (s.length - 1) + 1) fun t y => f (s.map (ℓ · y)) t • a := by
  have v := ov.valid
  obtain rfl | ne := eq_or_ne s []
  · simpa [hf.nil] using! IsCh.zero
  obtain ⟨j, mj⟩ := List.exists_mem_of_ne_nil _ ne
  rw [add_assoc, Nat.sub_add_cancel (List.length_pos_iff.2 ne)]
  have ls : IsLocallyConstant fun y => s.map (ℓ · y) := s.rec (.const _) fun j _ ih => (lc j).comp₂ ih List.cons
  have su (y) := (hf.per (s.map (ℓ · y)) (List.forall_mem_map.2 fun _ _ => mem ..)).toSup
  have inv (γ : Γ) (y) (t : List I) : f (s.map (ℓ · (γ • y))) (t.map (𝔉.act γ)) = f (s.map (ℓ · y)) t := by
    simpa [eqv, comp_def] using hf.eqv γ (s.map (ℓ · y)) t
  have ex (r : 𝒜') : ∀ l ∈ Set.range fun y => s.map (ℓ · y), ∃ T, Set.Finite T ∧ ∀ t, f l t ≠ 0 → Tame 𝔉 T r t := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨a, m, e⟩ := st r
    refine sup_tame v (e ▸ (su y).index v fun z => (hf.comm a m _ (mem j y)).1.relIndex_ne_zero (Subgroup.relIndex_eq_zero_of_le_right (fun γ h => ?_) z))
    exact mem_stab₁.2 (mem_stab.1 h _ (List.mem_map_of_mem mj))
  choose! T fT hT using ex
  obtain ⟨A, fA, hA⟩ := ov.cocpt
  have tm : Tm 𝔉 k (n + s.length : ℕ) fun (a : R) y t => f (s.map (ℓ · y)) t • a := by
    refine ⟨fun a y t z => ?_, fun a t => ls.comp (f · t • a), _,
      fA.biUnion fun r _ => (finite_image ls (compact_preimage cp fA)).biUnion fun l m => fT r l (Set.image_subset_range _ _ m), fun a y t z => ?_⟩
    · obtain ⟨l, -, b⟩ := (su y).supp t (left_ne_zero_of_smul z)
      exact ⟨by rintro rfl; simpa [ne] using l.symm, b, by simp [l]⟩
    · obtain ⟨r, m, γ, e⟩ := hA (k y)
      obtain rfl := eq_inv_smul_iff.2 e
      exact .of_mv v ((hT _ _ ⟨γ⁻¹ • y, rfl⟩ _ ((inv ..).trans_ne (left_ne_zero_of_smul z))).mono fun _ h =>
        Set.mem_biUnion m (Set.mem_biUnion ⟨γ⁻¹ • y, by simpa [ov.ℓ_smul], rfl⟩ h))
  obtain ⟨sup, fin⟩ := ov.sup tm (fun t y => f (s.map (ℓ · y)) t • a) fun _ _ z => ⟨a, z⟩
  exact ⟨sup, fun t => (mem_schwartz_iff_locallyConstant_finite_image ov.lc cp _).2 ⟨tm.lc a t, fin t⟩, fun γ t => funext fun y => by rw [hρ, ← inv γ (γ⁻¹ • y), smul_inv_smul]⟩

theorem mapCo_bar_fundamental_family {ρ : Γ → (Y → ZMod p) → Y → ZMod p} (hρ : ∀ γ a y, ρ γ a y = a (γ⁻¹ • y)) (D : SystemDiagram p fun _ : SingleObj Q => 𝔉.sys ρ (OrientedSphereDiagram.schwartzFunctions₃ (ZMod p) Y))
    (T : Act (SingleObj Q) V) (base : ∀ {i j : SingleObj Q} (φ : i ⟶ j) (s : List V) t,
      D.map φ (fun y => (f (s.map (ℓ · y)) t : ZMod p)) = fun y => (f ((s.map (T.act φ)).map (ℓ · y)) (t.map (D.act φ)) : ZMod p)) :
    (Fam.bar T (.const p _ (ZMod p))).MapCo (𝟭 _) D.cx n fun _ s a => 𝔉.sum fun t => (𝔉.sys ρ (OrientedSphereDiagram.schwartzFunctions₃ (ZMod p) Y)).of t fun y => f (s.map (ℓ · y)) t • a := by
  have v := ov.valid
  obtain ⟨ρ, rfl⟩ : ∃ r : Representation (ZMod p) Γ (Y → ZMod p), ρ = fun γ => ⇑(r γ) :=
    ⟨⟨⟨fun γ => ⟨⟨ρ γ, fun _ _ => by ext; simp [hρ]⟩, fun _ _ => by ext; simp [hρ]⟩, by ext; simp [hρ]⟩, fun _ _ => by ext; simp [hρ, mul_smul]⟩, rfl⟩
  have val := (D.valid (SingleObj.star Q)).1
  have sb (γ) : ∀ a ∈ OrientedSphereDiagram.schwartzFunctions₃ _ Y, ρ γ a ∈ OrientedSphereDiagram.schwartzFunctions₃ _ Y := by simpa [ov.ok] using val.sub_act γ []
  have c := isCh_map_labels_smul ov cp hf st lc mem eqv hρ
  let η (s : List V) (a : ZMod p) := ch 𝔉 ρ (OrientedSphereDiagram.schwartzFunctions₃ _ Y) fun t y => f (s.map (ℓ · y)) t • a
  have e (s a) : co 𝔉 ρ _ (η s a) = _ := (c s a).mixed.funOfChain_chainOfFun v
  have nil (a) : η [] a = 0 := co_inj v sb (by ext; simp [e, hf.nil])
  have add (s a b) : η s (a + b) = η s a + η s b := co_inj v sb (by ext; simp [e])
  refine ⟨⟨fun _ => ⟨nil, fun s _ a _ b _ => add s a b, fun s _ a _ (z : a = 0) => show η s a = 0 by simpa [z] using add s 0 0⟩, fun _ s ne a _ => ?_,
    fun φ s _ a _ => ?_⟩, fun _ s _ a _ => show d (η s a) = cob (η · a) s from co_inj v sb ?_⟩
  · exact chainOfFun_mem_grading fun t z => by have := ((c s a).sup.supp t z).1; have := List.length_pos_iff.2 ne; omega
  · refine (sum_semilinear v (D.isMap φ).act (D.isMap (inv φ)).act (by simp [← D.act_comp, D.act_id]) (by simp [← D.act_comp, D.act_id]) _ fun γ t => ?_).symm.trans
      (.trans (congrArg _ (funext fun t => ?_)) ((c s a).mixed.map_chainOfFun v _).symm)
    · exact (congrArg _ ((c _ a).eqv γ t)).trans (val.of_act γ ((c _ a).mixed.sub t))
    · refine .trans (congrArg _ ?_) ((D.isMap φ).map_of ((c s a).mixed.sub t)).symm
      simpa [Pi.smul_def, mul_comm] using ((ZMod.map_smul (D.map φ) a _).trans (congrArg (a • ·) (base φ s t))).symm
  · ext t y
    have g (s : List V) : ∀ x ∈ s.map (ℓ · y), x ∈ good := List.forall_mem_map.2 fun _ _ => mem ..
    rw [co_d v sb, e, ((c s a).sup.lf v).del_apply, ((hf.per _ (g s)).toSup.lf v).del_smul, map_cob]
    simp only [e, cob_apply]
    refine .trans (congrArg (· • a) ?_) (map_cob (zmultiplesHom _ a) (fun s : List V => f (s.map (ℓ · y)) t) s)
    unfold del; split_ifs with z
    · rw [hf.closed _ (g s) t z.1 z.2, cob_map]
    · refine (cob_eq_zero fun r _ _ => by_contra fun ne => ?_).symm
      obtain ⟨l, -, b⟩ := (hf.per _ (g r)).toSup.supp t ne
      exact z ⟨by rintro rfl; cases r; exacts [ne (by simp [hf.nil]), by simp at l], b⟩

end ArtinAllFields.SphereSpectrum.PoincareDuality₃
