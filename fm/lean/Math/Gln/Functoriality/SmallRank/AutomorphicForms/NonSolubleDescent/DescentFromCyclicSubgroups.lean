import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.TraceFunctionFormalism
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
namespace PoleCountFunctional
variable {Γ : Type} [Group Γ] [Fintype Γ] {A : Type} [CommRing A] [Algebra ℂ A] (D : Dat Γ ⊥ A)

def dl (x : Γ) : A := D.cl (Pi.single x 1)
def CyclicDescentSum (t : Subgroup Γ → A) : A := ∑ x : Γ, dl D x * t (Subgroup.zpowers x)

lemma delta_mul_cl (x : Γ) (f : Γ → ℂ) : dl D x * D.cl f = f x • dl D x := by
  unfold dl
  rw [← map_mul, ← map_smul]
  congr 1
  ext y
  by_cases h : y = x
  · subst h; simp
  · simp [h]

lemma cl_eq (f : Γ → ℂ) : D.cl f = ∑ x, f x • dl D x := by
  unfold dl
  simp only [← map_smul, ← map_sum]
  congr 1
  ext y
  simp [Finset.sum_apply, Pi.single_apply]

lemma mem_z_ind (x : Γ) : subgroupIndicator₂ (Subgroup.zpowers x) x = 1 := by
  simp [subgroupIndicator₂]

lemma extendChar_trivial (H : Subgroup Γ) : ec H 1 = subgroupIndicator₂ H := by
  ext x
  by_cases h : x ∈ H <;> simp [ec, e0, subgroupIndicator₂, h]

lemma extendChar_mul_indicator (H : Subgroup Γ) (ψ : H →* ℂˣ) : ec H ψ * subgroupIndicator₂ H = ec H ψ := by
  ext x
  by_cases h : x ∈ H <;> simp [ec, e0, subgroupIndicator₂, h]

lemma ind_inv (H : Subgroup Γ) : (fun x => subgroupIndicator₂ H x⁻¹) = subgroupIndicator₂ H := by
  ext x
  simp [subgroupIndicator₂]

variable {D} {a : A} {t : Subgroup Γ → A}

lemma isSolvable_zpowers (x : Γ) : Group.IsSolvable (Subgroup.zpowers x) := inferInstance

lemma r_V (ht : D.Fam (fun H => Group.IsSolvable H) a t) (H : Subgroup Γ) (hH : Group.IsSolvable H) :
    D.r H (CyclicDescentSum D t) = t H := by
  have h1 : ∀ x : Γ, subgroupIndicator₂ H x • (dl D x * t (Subgroup.zpowers x)) = subgroupIndicator₂ H x • (dl D x * t H) := by
    intro x
    by_cases hx : x ∈ H
    · have hz : Subgroup.zpowers x ≤ H := by simpa using hx
      have e := (ht H hH).2.1 _ hz
      unfold Dat.r at e
      rw [← e, ← mul_assoc, delta_mul_cl, mem_z_ind, one_smul]
    · simp [subgroupIndicator₂, hx]
  have h2 : D.cl (subgroupIndicator₂ H) * t H = t H := D.supp H _ (ht H hH).1.1
  calc D.r H (CyclicDescentSum D t) = ∑ x, subgroupIndicator₂ H x • (dl D x * t (Subgroup.zpowers x)) := by
        unfold Dat.r CyclicDescentSum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← mul_assoc, mul_comm (D.cl _), delta_mul_cl, smul_mul_assoc]
    _ = ∑ x, subgroupIndicator₂ H x • (dl D x * t H) := Finset.sum_congr rfl fun x _ => h1 x
    _ = D.cl (subgroupIndicator₂ H) * t H := by
        rw [cl_eq D (subgroupIndicator₂ H), Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => (smul_mul_assoc _ _ _).symm
    _ = t H := h2

lemma act_delta₂ (g x : Γ) : D.act g (dl D x) = dl D (g * x * g⁻¹) := by
  unfold dl
  rw [D.act_cl]
  congr 1
  ext y
  have : g⁻¹ * y * g = x ↔ y = g * x * g⁻¹ := by
    constructor
    · rintro rfl; group
    · rintro rfl; group
  simp only [Pi.single_apply, this]

lemma inv_V (ht : D.Fam (fun H => Group.IsSolvable H) a t) (g : Γ) : D.act g (CyclicDescentSum D t) = CyclicDescentSum D t := by
  unfold CyclicDescentSum
  rw [map_sum]
  refine Fintype.sum_equiv (MulAut.conj g).toEquiv _ _ fun x => ?_
  rw [map_mul, act_delta₂, (ht _ (isSolvable_zpowers x)).2.2 g]
  have : cj g (Subgroup.zpowers x) = Subgroup.zpowers (g * x * g⁻¹) := by
    unfold cj
    rw [MonoidHom.map_zpowers]
    rfl
  rw [this]
  rfl

lemma innerProduct_sum_zsmul_left {I : Type} [Fintype I] (K : Subgroup Γ) (m : I → ℤ) (b : I → A) (c : A) :
    D.ip K (∑ i, m i • b i) c = ∑ i, (m i : ℚ) * D.ip K (b i) c := by
  unfold Dat.ip
  rw [Finset.sum_mul, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, map_zsmul, zsmul_eq_mul, mul_div_assoc]

end PoleCountFunctional
open PoleCountFunctional in
theorem PoleCountFunctional.delta_sum_descent_of_brauer (hB : Bas) (hF : Free) (hBr : BrauerInductionSolvable) : DescentFromSolvableFamily := by
  intro Γ _ _ A _ _ D a ha t ht
  obtain ⟨b1, b2, b3, -, -, b6, -, b8, b9⟩ := hB Γ ⊥ A D
  obtain ⟨I, _, m, H, ψ, hs, hsum, hm⟩ := hBr Γ
  have hinv : ∀ K, D.Inv K (CyclicDescentSum D t) := fun K h _ => inv_V ht h
  let w : I → A := fun i => D.cl (ec (H i) (ψ i)) * t (H i)
  have htC : ∀ i, t (H i) ∈ D.C (H i) := fun i => (ht _ (hs i)).1.1
  have hwC : ∀ i, w i ∈ D.C (H i) := fun i =>
    D.tw _ _ ((b9 (H i)).2.1 (ψ i)).1 ((b9 (H i)).2.1 (ψ i)).2 _ (htC i)
  have hcw : ∀ i, D.cl (ec (H i) (ψ i)) * CyclicDescentSum D t = w i := by
    intro i
    have := r_V ht _ (hs i)
    unfold Dat.r at this
    show _ = D.cl (ec (H i) (ψ i)) * t (H i)
    rw [← this, ← mul_assoc, ← map_mul, extendChar_mul_indicator]
  have hV : CyclicDescentSum D t = ∑ i, m i • D.i ⊤ (H i) (w i) := by
    calc CyclicDescentSum D t = D.cl (∑ i, (m i : ℂ) • inducedFunction ⊤ (H i) (ec (H i) (ψ i))) * CyclicDescentSum D t := by
          rw [hsum, map_one, one_mul]
      _ = _ := by
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, smul_mul_assoc, ← b3 _ _ _ _ (hinv ⊤), hcw, Int.cast_smul_eq_zsmul]
  have hcl : CyclicDescentSum D t ∈ AddSubgroup.closure (D.C ⊤) := by
    rw [hV]
    refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ ?_ _
    exact (b8 (H i) ⊤ bot_le le_top).2.2.1 _ (AddSubgroup.subset_closure (hwC i))
  have hip : ∀ i, D.ip (H i) (w i) (CyclicDescentSum D t) = if ψ i = 1 then 1 else 0 := by
    intro i
    have e1 : D.ip (H i) (w i) (CyclicDescentSum D t) = D.ip (H i) (w i) (t (H i)) := by
      conv_lhs => rw [← D.supp _ _ (hwC i)]
      rw [b2, ind_inv]
      have := r_V ht _ (hs i)
      unfold Dat.r at this
      rw [this]
    have hc : (Nat.card (H i) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := H i)).ne'
    have e2 : w i = t (H i) ↔ ψ i = 1 := by
      constructor
      · intro h
        refine hF Γ ⊥ A D (H i) bot_le _ (htC i) ?_ (ψ i) ?_ h
        · rw [(ht _ (hs i)).1.2]
          have := (ht ⊥ inferInstance).1
          have e := this.2
          unfold Dat.r at e
          rw [D.supp _ _ this.1] at e
          rw [← e]
          exact this.1
        · intro x hx
          have : x = 1 := Subtype.ext (by simpa using hx)
          simp [this]
      · intro h
        show D.cl (ec (H i) (ψ i)) * t (H i) = _
        rw [h, extendChar_trivial]
        exact D.supp _ _ (htC i)
    rw [e1]
    unfold Dat.ip
    rw [D.orth _ _ (hwC i) _ (htC i)]
    by_cases h : ψ i = 1
    · rw [if_pos (e2.2 h), if_pos h, div_self hc]
    · rw [if_neg (fun h' => h (e2.1 h')), if_neg h, zero_div]
  have hone : D.ip ⊤ (CyclicDescentSum D t) (CyclicDescentSum D t) = 1 := by
    conv_lhs => arg 3; rw [hV]
    rw [innerProduct_sum_zsmul_left]
    have e : ∀ i, (m i : ℚ) * D.ip ⊤ (D.i ⊤ (H i) (w i)) (CyclicDescentSum D t) = if ψ i = 1 then (m i : ℚ) else 0 := by
      intro i
      rw [b1 _ _ _ _ (hinv ⊤), hip]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_filter]
    exact_mod_cast hm
  have h0 : t ⊥ = a := by
    have h := (ht ⊥ inferInstance).1
    have e := h.2
    unfold Dat.r at e
    rwa [D.supp _ _ h.1] at e
  have hr : D.r ⊥ (CyclicDescentSum D t) = a := by
    rw [r_V ht ⊥ inferInstance, h0]
  obtain ⟨n, hn, hd⟩ := D.dim ⊥ a ha
  have hdim : D.Dim (CyclicDescentSum D t) n := by
    unfold Dat.Dim
    rw [← hd, ← hr]
    unfold Dat.r
    rw [← mul_assoc, D.u_cl]
    simp [subgroupIndicator₂]
  exact ⟨CyclicDescentSum D t, b6 ⊤ _ hcl hone n hn hdim, hr⟩

end NonSolubleDescent
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
namespace GoodExtensionStep
section grp
variable {Γ : Type} [Group Γ]

lemma mem_conjSubgroup_iff_conj_mem {g : Γ} {H : Subgroup Γ} {x : Γ} : x ∈ cj g H ↔ g⁻¹ * x * g ∈ H := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : g⁻¹ * ((MulAut.conj g).toMonoidHom y) * g = y := by simp [mul_assoc]
    rwa [this]
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

lemma conjSubgroup_bot_eq_bot (g : Γ) : cj g (⊥ : Subgroup Γ) = ⊥ := Subgroup.map_bot _

lemma conj_conj_inv_subgroup (g : Γ) (Q : Subgroup Γ) : cj g (cj g⁻¹ Q) = Q := by
  ext x
  rw [mem_conjSubgroup_iff_conj_mem, mem_conjSubgroup_iff_conj_mem]
  have : g⁻¹⁻¹ * (g⁻¹ * x * g) * g⁻¹ = x := by group
  rw [this]

lemma conj_inv_le_of_le_conj {g : Γ} {Q H : Subgroup Γ} (h : Q ≤ cj g H) : cj g⁻¹ Q ≤ H := by
  intro x hx
  have h1 := h (mem_conjSubgroup_iff_conj_mem.1 hx)
  have h2 := mem_conjSubgroup_iff_conj_mem.1 h1
  have : g⁻¹ * (g⁻¹⁻¹ * x * g⁻¹) * g = x := by group
  rwa [this] at h2

lemma subgroupIndicator_mul_of_le₂ {H' H : Subgroup Γ} (h : H' ≤ H) : subgroupIndicator₂ H' * subgroupIndicator₂ H = subgroupIndicator₂ H' := by
  funext x
  by_cases hx : x ∈ H'
  · simp [subgroupIndicator₂, hx, h hx]
  · simp [subgroupIndicator₂, hx]

lemma extendChar_one_eq_subgroupIndicator (H : Subgroup Γ) : ec H 1 = subgroupIndicator₂ H := by
  funext x
  by_cases hx : x ∈ H <;> simp [ec, e0, subgroupIndicator₂, hx]

def res {H' H : Subgroup Γ} (h : H' ≤ H) (ψ : H →* ℂˣ) : H' →* ℂˣ := ψ.comp (Subgroup.inclusion h)

def conjugateSubgroupCharacter (g : Γ) {Q : Subgroup Γ} (ψ : Q →* ℂˣ) : cj g Q →* ℂˣ :=
  MonoidHom.mk' (fun x => ψ ⟨g⁻¹ * x * g, mem_conjSubgroup_iff_conj_mem.1 x.2⟩) (by
    intro x y
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    group)

lemma PP.bot : PP (⊥ : Subgroup Γ) := ⟨2, Nat.prime_two, IsPGroup.of_bot⟩

lemma PP.mono {Q' Q : Subgroup Γ} (h : Q' ≤ Q) (hp : PP Q) : PP Q' := by
  obtain ⟨p, h1, h2⟩ := hp
  exact ⟨p, h1, h2.to_le h⟩

lemma PP.cj {Q : Subgroup Γ} (g : Γ) (hp : PP Q) : PP (cj g Q) := by
  obtain ⟨p, h1, h2⟩ := hp
  exact ⟨p, h1, h2.map _⟩

lemma solv_mono {Q' Q : Subgroup Γ} (h : Q' ≤ Q) (hs : Group.IsSolvable Q) : Group.IsSolvable Q' :=
  Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion h) (Subgroup.inclusion_injective h)

lemma isSolvable_conj_subgroup {Q : Subgroup Γ} (g : Γ) (hs : Group.IsSolvable Q) : Group.IsSolvable (cj g Q) :=
  Group.isSolvable_of_surjective (f := ((MulAut.conj g).toMonoidHom.subgroupMap Q)) (MonoidHom.subgroupMap_surjective _ _)

lemma PP.solv [Finite Γ] {Q : Subgroup Γ} (hp : PP Q) : Group.IsSolvable Q := by
  obtain ⟨p, h1, h2⟩ := hp
  have : Fact p.Prime := ⟨h1⟩
  have := h2.isNilpotent
  infer_instance
end grp

section dat
variable {Γ : Type} [Group Γ] [Fintype Γ] {A : Type} [CommRing A] [Algebra ℂ A] (D : Dat Γ ⊥ A)

lemma r_r {H' H : Subgroup Γ} (h : H' ≤ H) (b : A) : D.r H' (D.r H b) = D.r H' b := by
  simp only [Dat.r, ← mul_assoc, ← map_mul, subgroupIndicator_mul_of_le₂ h]

lemma act_class_subgroupIndicator (g : Γ) (H : Subgroup Γ) : D.act g (D.cl (subgroupIndicator₂ H)) = D.cl (subgroupIndicator₂ (cj g H)) := by
  rw [D.act_cl]
  congr 1
  funext x
  simp only [subgroupIndicator₂, mem_conjSubgroup_iff_conj_mem]

lemma act_r (g : Γ) (H : Subgroup Γ) (b : A) : D.act g (D.r H b) = D.r (cj g H) (D.act g b) := by
  simp only [Dat.r, map_mul, act_class_subgroupIndicator]

lemma restrict_class_extendChar_mul {H' H : Subgroup Γ} (h : H' ≤ H) (ψ : H →* ℂˣ) (b : A) :
    D.r H' (D.cl (ec H ψ) * b) = D.cl (ec H' (res h ψ)) * D.r H' b := by
  have e : subgroupIndicator₂ H' * ec H ψ = ec H' (res h ψ) * subgroupIndicator₂ H' := by
    funext x
    by_cases hx : x ∈ H'
    · simp [subgroupIndicator₂, ec, e0, hx, h hx, res, Subgroup.inclusion]
    · simp [subgroupIndicator₂, ec, e0, hx]
  simp only [Dat.r]
  rw [← mul_assoc, ← map_mul, e, map_mul, mul_assoc]

lemma act_class_extendChar (g : Γ) {Q : Subgroup Γ} (ψ : Q →* ℂˣ) :
    D.act g (D.cl (ec Q ψ)) = D.cl (ec (cj g Q) (conjugateSubgroupCharacter g ψ)) := by
  rw [D.act_cl]
  congr 1
  funext x
  by_cases hx : x ∈ cj g Q
  · have h2 := mem_conjSubgroup_iff_conj_mem.1 hx
    simp [ec, e0, hx, h2, conjugateSubgroupCharacter]
  · have h2 : g⁻¹ * x * g ∉ Q := fun h => hx (mem_conjSubgroup_iff_conj_mem.2 h)
    simp [ec, e0, hx, h2]

variable {D}

lemma res_mem (hB : Bas) {H' H : Subgroup Γ} (h : H' ≤ H) {b : A} (hb : b ∈ D.C H) (h0 : D.r ⊥ b ∈ D.C ⊥) :
    D.r H' b ∈ D.C H' :=
  ((hB Γ ⊥ A D).2.2.2.2.2.2.2.1 H' H bot_le h).1 b hb h0

lemma class_extendChar_mem_characters_of_basic (hB : Bas) (H : Subgroup Γ) (ψ : H →* ℂˣ) : D.cl (ec H ψ) ∈ D.X H :=
  ((hB Γ ⊥ A D).2.2.2.2.2.2.2.2 H).2.1 ψ

lemma T_bot {a c : A} (hc : c ∈ D.T ⊥ a) : c = a := by
  have h := hc.2
  rwa [show D.r ⊥ c = c from D.supp ⊥ c hc.1] at h

variable (D)
def Good (a : A) (t₀ : Subgroup Γ → A) (H : Subgroup Γ) (b : A) : Prop :=
  b ∈ D.T H a ∧ ∀ Q ≤ H, PP Q → D.r Q b = t₀ Q
variable {D}
variable {a : A} {t₀ : Subgroup Γ → A}

lemma good_res (hB : Bas) (ha : a ∈ D.C ⊥) {H' H : Subgroup Γ} (h : H' ≤ H) {b : A} (hb : Good D a t₀ H b) :
    Good D a t₀ H' (D.r H' b) :=
  ⟨⟨res_mem hB h hb.1.1 (by rw [hb.1.2]; exact ha), by rw [r_r D bot_le]; exact hb.1.2⟩,
    fun Q hQ hp => by rw [r_r D hQ]; exact hb.2 Q (hQ.trans h) hp⟩

lemma good_act (hi : D.Inv ⊤ a) (F0 : D.Fam PP a t₀) (g : Γ) {H : Subgroup Γ} {b : A} (hb : Good D a t₀ H b) :
    Good D a t₀ (cj g H) (D.act g b) := by
  refine ⟨⟨D.conj H g b hb.1.1, ?_⟩, ?_⟩
  · have h := act_r D g ⊥ b
    rw [conjSubgroup_bot_eq_bot, hb.1.2, hi g (Subgroup.mem_top g)] at h
    exact h.symm
  · intro Q hQ hp
    have e := conj_conj_inv_subgroup g Q
    have hp' : PP (cj g⁻¹ Q) := PP.cj _ hp
    have hle : cj g⁻¹ Q ≤ H := conj_inv_le_of_le_conj hQ
    calc D.r Q (D.act g b) = D.r (cj g (cj g⁻¹ Q)) (D.act g b) := by rw [e]
      _ = D.act g (D.r (cj g⁻¹ Q) b) := (act_r D g _ b).symm
      _ = D.act g (t₀ (cj g⁻¹ Q)) := by rw [hb.2 _ hle hp']
      _ = t₀ (cj g (cj g⁻¹ Q)) := (F0 _ hp').2.2 g
      _ = t₀ Q := by rw [e]

lemma char_triv (hT : Tors) (ha : a ∈ D.C ⊥) {Q : Subgroup Γ} (hs : Group.IsSolvable Q) {c : A} (hc : c ∈ D.T Q a)
    {φ : Q →* ℂˣ} (h : c = D.cl (ec Q φ) * c) : φ = 1 :=
  (hT Γ A D Q hs a ha c hc c hc).unique h (by rw [extendChar_one_eq_subgroupIndicator]; exact (D.supp Q c hc.1).symm)

lemma good_unique (hG : CyclicQuotientStepsExist) (hT : Tors) (ha : a ∈ D.C ⊥) (F0 : D.Fam PP a t₀) {H : Subgroup Γ}
    (hs : Group.IsSolvable H) {b b' : A} (hb : Good D a t₀ H b) (hb' : Good D a t₀ H b') : b = b' := by
  obtain ⟨ψ, hψ, -⟩ := hT Γ A D H hs a ha b hb.1 b' hb'.1
  have h1 : ψ = 1 := by
    apply (hG Γ).2.2.2.2 H ψ
    intro x hx
    have hQ : Subgroup.zpowers (x : Γ) ≤ H := by
      rw [Subgroup.zpowers_le]; exact x.2
    have e : D.r _ b = _ := restrict_class_extendChar_mul D hQ ψ b' ▸ congrArg (D.r _) hψ
    rw [hb.2 _ hQ hx, hb'.2 _ hQ hx] at e
    have h2 := char_triv hT ha (PP.solv hx) (F0 _ hx).1 e
    have h3 := DFunLike.congr_fun h2 ⟨x, Subgroup.mem_zpowers _⟩
    exact h3
  subst h1
  rw [hψ, extendChar_one_eq_subgroupIndicator]
  exact D.supp H b' hb'.1.1
end dat
end GoodExtensionStep
end NonSolubleDescent
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
namespace GoodExtensionStep
section dat
variable {Γ : Type} [Group Γ] [Fintype Γ] {A : Type} [CommRing A] [Algebra ℂ A] {D : Dat Γ ⊥ A}
variable {a : A} {t₀ : Subgroup Γ → A}

lemma ext_step (hB : Bas) (hT : Tors) (hS : StableCharactersExtend) (ha : a ∈ D.C ⊥) (F0 : D.Fam PP a t₀) {H : Subgroup Γ} {w : A}
    (hw : w ∈ D.T H a) : ∃ b, Good D a t₀ H b := by
  have hrw : ∀ Q, Q ≤ H → D.r Q w ∈ D.T Q a := fun Q hQ =>
    ⟨res_mem hB hQ hw.1 (by rw [hw.2]; exact ha), by rw [r_r D bot_le]; exact hw.2⟩
  have hps : ∀ Q (hQ : Q ≤ H) (hp : PP Q), ∃ φ : Q →* ℂˣ, t₀ Q = D.cl (ec Q φ) * D.r Q w :=
    fun Q hQ hp => (hT Γ A D Q (PP.solv hp) a ha _ (F0 Q hp).1 _ (hrw Q hQ)).exists
  choose ps hps using hps
  have uniq : ∀ Q (hQ : Q ≤ H) (hp : PP Q) (φ : Q →* ℂˣ), t₀ Q = D.cl (ec Q φ) * D.r Q w → φ = ps Q hQ hp :=
    fun Q hQ hp φ h => (hT Γ A D Q (PP.solv hp) a ha _ (F0 Q hp).1 _ (hrw Q hQ)).unique h (hps Q hQ hp)
  have hres : ∀ Q' Q (hl : Q' ≤ Q) (hQ : Q ≤ H) (hp : PP Q),
      ps Q' (hl.trans hQ) (PP.mono hl hp) = res hl (ps Q hQ hp) := by
    intro Q' Q hl hQ hp
    symm
    apply uniq
    have h1 := (F0 Q hp).2.1 Q' hl
    rw [hps Q hQ hp, restrict_class_extendChar_mul D hl, r_r D hl] at h1
    exact h1.symm
  have hcj : ∀ Q (hQ : Q ≤ H) (hp : PP Q) (h : Γ) (hh : h ∈ H) (hQ' : cj h Q ≤ H),
      ps (cj h Q) hQ' (PP.cj h hp) = conjugateSubgroupCharacter h (ps Q hQ hp) := by
    intro Q hQ hp h hh hQ'
    symm
    apply uniq
    have h1 := (F0 Q hp).2.2 h
    rw [hps Q hQ hp, map_mul, act_class_extendChar, act_r, D.inv H w hw.1 h hh] at h1
    exact h1.symm
  obtain ⟨f, hf⟩ : ∃ f : Γ → ℂˣ, ∀ Q (hQ : Q ≤ H) (hp : PP Q) (x : Γ) (hx : x ∈ Q),
      f x = ps Q hQ hp ⟨x, hx⟩ := by
    refine ⟨fun x => if h : x ∈ H ∧ PP (Subgroup.zpowers x) then
      ps _ (Subgroup.zpowers_le.2 h.1) h.2 ⟨x, Subgroup.mem_zpowers x⟩ else 1, ?_⟩
    intro Q hQ hp x hx
    have hz : Subgroup.zpowers x ≤ Q := Subgroup.zpowers_le.2 hx
    have h := hres _ Q hz hQ hp
    show dite _ _ _ = _
    rw [dif_pos ⟨hQ hx, PP.mono hz hp⟩, h]
    rfl
  have hmul : ∀ Q ≤ H, PP Q → ∀ x ∈ Q, ∀ y ∈ Q, f (x * y) = f x * f y := fun Q hQ hp x hx y hy => by
    rw [hf Q hQ hp x hx, hf Q hQ hp y hy, hf Q hQ hp _ (Q.mul_mem hx hy), ← map_mul]
    rfl
  have hinv : ∀ h ∈ H, ∀ x ∈ H, PP (Subgroup.zpowers x) → f (h * x * h⁻¹) = f x := fun h hh x hx hp => by
    have hQ : Subgroup.zpowers x ≤ H := Subgroup.zpowers_le.2 hx
    have hQ' : cj h (Subgroup.zpowers x) ≤ H := by
      rintro _ ⟨y, hy, rfl⟩
      exact H.mul_mem (H.mul_mem hh (hQ hy)) (H.inv_mem hh)
    have e : h⁻¹ * (h * x * h⁻¹) * h = x := by group
    have hm : h * x * h⁻¹ ∈ cj h (Subgroup.zpowers x) :=
      mem_conjSubgroup_iff_conj_mem.2 (by rw [e]; exact Subgroup.mem_zpowers x)
    rw [hf _ hQ' (PP.cj h hp) _ hm, hcj _ hQ hp h hh hQ', hf _ hQ hp x (Subgroup.mem_zpowers x)]
    show ps _ hQ hp _ = _
    congr 1
    exact Subtype.ext e
  obtain ⟨ψ, hψ⟩ := hS Γ H f hmul hinv
  have key : ∀ Q ≤ H, PP Q → D.r Q (D.cl (ec H ψ) * w) = t₀ Q := by
    intro Q hQ hp
    have e : res hQ ψ = ps Q hQ hp := by
      apply MonoidHom.ext
      intro x
      have hz : PP (Subgroup.zpowers (x : Γ)) := PP.mono (Subgroup.zpowers_le.2 x.2) hp
      have h := hψ ⟨x, hQ x.2⟩ hz
      rw [hf Q hQ hp x x.2] at h
      exact h
    rw [restrict_class_extendChar_mul D hQ, e]
    exact (hps Q hQ hp).symm
  have hc := class_extendChar_mem_characters_of_basic (D := D) hB H ψ
  refine ⟨_, ⟨D.tw H _ hc.1 hc.2 w hw.1, ?_⟩, key⟩
  rw [key ⊥ bot_le PP.bot]
  exact T_bot (F0 ⊥ PP.bot).1

lemma exists_good (hB : Bas) (hG : CyclicQuotientStepsExist) (hC : Cyc) (hT : Tors) (hS : StableCharactersExtend) (ha : a ∈ D.C ⊥) (hi : D.Inv ⊤ a)
    (F0 : D.Fam PP a t₀) (n : ℕ) : ∀ H : Subgroup Γ, Nat.card H = n → Group.IsSolvable H → ∃ b, Good D a t₀ H b := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H hn hs
  by_cases hbot : H = ⊥
  · subst hbot
    have h0 := T_bot (F0 ⊥ PP.bot).1
    refine ⟨a, ⟨ha, D.supp ⊥ a ha⟩, fun Q hQ hp => ?_⟩
    obtain rfl := le_bot_iff.1 hQ
    rw [h0]
    exact D.supp ⊥ a ha
  · obtain ⟨p, H₁, hst⟩ := (hG Γ).1 H hs hbot
    have hle := hst.2.1
    have hcard : Nat.card H₁ < n := by
      have h1 := Subgroup.card_mul_index (H₁.subgroupOf H)
      have h2 : Nat.card (H₁.subgroupOf H) = Nat.card H₁ :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
      have h3 : (H₁.subgroupOf H).index = p := hst.2.2.2
      rw [h2, h3, hn] at h1
      have hp2 := hst.1.two_le
      have hpos : 0 < Nat.card H₁ := Nat.card_pos
      rw [← h1]
      nlinarith
    obtain ⟨b₁, hb₁⟩ := ih _ hcard H₁ rfl (solv_mono hle hs)
    have hinv : D.Inv H b₁ := by
      intro h hh
      have hc : cj h H₁ = H₁ := by
        ext x
        rw [mem_conjSubgroup_iff_conj_mem]
        constructor
        · intro hx
          have := hst.2.2.1 h hh _ hx
          have e : h * (h⁻¹ * x * h) * h⁻¹ = x := by group
          rwa [e] at this
        · intro hx
          have := hst.2.2.1 h⁻¹ (H.inv_mem hh) x hx
          rwa [inv_inv] at this
      have h1 := good_act hi F0 h hb₁
      rw [hc] at h1
      exact good_unique hG hT ha F0 (solv_mono hle hs) h1 hb₁
    obtain ⟨w, hw, hrw⟩ := (hC Γ ⊥ A D p H₁ H bot_le hst).1 b₁ hb₁.1.1 hinv
    refine ext_step hB hT hS ha F0 (w := w) ⟨hw, ?_⟩
    rw [← r_r D (bot_le : ⊥ ≤ H₁), hrw]
    exact hb₁.1.2
end dat
end GoodExtensionStep

open GoodExtensionStep in
theorem familyFromPGroupFamilies_holds (hB : Bas) (hG : CyclicQuotientStepsExist) (hC : Cyc) (hT : Tors) (hS : StableCharactersExtend) : FamilyFromPGroupFamilies := by
  intro Γ _ _ A _ _ D a ha hi hfam
  choose tp htp using hfam
  obtain ⟨t₀, ht0⟩ : ∃ t₀ : Subgroup Γ → A, ∀ (p : ℕ) (hp : p.Prime) (Q : Subgroup Γ), IsPGroup p Q → t₀ Q = tp p hp Q := by
    refine ⟨fun Q => if h : PP Q then tp h.choose h.choose_spec.1 Q else 0, ?_⟩
    intro p hp Q hQ
    have hPP : PP Q := ⟨p, hp, hQ⟩
    show dite _ _ _ = _
    rw [dif_pos hPP]
    have gen : ∀ (q : ℕ) (hq : q.Prime), IsPGroup q Q → tp q hq Q = tp p hp Q := by
      intro q hq hqg
      by_cases e : q = p
      · subst e; rfl
      · have : Fact p.Prime := ⟨hp⟩
        have : Fact q.Prime := ⟨hq⟩
        have hb : Q = ⊥ := disjoint_self.1 (IsPGroup.disjoint_of_ne q p e Q Q hqg hQ)
        subst hb
        rw [T_bot (htp p hp ⊥ IsPGroup.of_bot).1, T_bot (htp q hq ⊥ IsPGroup.of_bot).1]
    exact gen _ _ hPP.choose_spec.2
  have F0 : D.Fam PP a t₀ := by
    rintro Q ⟨p, hp, h⟩
    have F := htp p hp Q h
    rw [ht0 p hp Q h]
    refine ⟨F.1, fun Q' hl => ?_, fun g => ?_⟩
    · rw [ht0 p hp Q' (h.to_le hl)]
      exact F.2.1 Q' hl
    · rw [ht0 p hp (cj g Q) (h.map _)]
      exact F.2.2 g
  have ex : ∀ H : Subgroup Γ, Group.IsSolvable H → ∃ b, Good D a t₀ H b := fun H hs =>
    exists_good hB hG hC hT hS ha hi F0 _ H rfl hs
  choose! t ht using ex
  refine ⟨t, fun Q hs => ⟨(ht Q hs).1, fun Q' hl => ?_, fun g => ?_⟩⟩
  · have hs' := solv_mono hl hs
    exact good_unique hG hT ha F0 hs' (good_res hB ha hl (ht Q hs)) (ht Q' hs')
  · have hs' := isSolvable_conj_subgroup g hs
    exact good_unique hG hT ha F0 hs' (good_act hi F0 g (ht Q hs)) (ht _ hs')

end NonSolubleDescent
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
namespace PoleCountFunctional

lemma sum_sig {M J : Type} [AddCommMonoid M] (S : Finset J) (n : J → ℕ) (w : J → M) :
    ∑ i : (Σ j : S, Fin (n j)), w i.1.1 = ∑ j ∈ S, n j • w j := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact Finset.sum_coe_sort S (fun j => n j • w j)

lemma key {A J : Type} [AddCommGroup A] (y : J → A) (pole : J → Prop)
    (hrel : ∀ (I I' : Type) [Fintype I] [Fintype I'] (p : I → J) (q : I' → J),
      ∑ i, y (p i) = ∑ i, y (q i) →
      (Finset.univ.filter fun i => pole (p i)).card = (Finset.univ.filter fun i => pole (q i)).card)
    (f : J →₀ ℤ) (hf : ∑ j ∈ f.support, f j • y j = 0) :
    ∑ j ∈ f.support, f j • (if pole j then (1 : ℚ) else 0) = 0 := by
  have e : ∀ j, (((f j).toNat : ℤ) - ((-f j).toNat : ℤ)) = f j := fun j => Int.toNat_sub_toNat_neg _
  have h := hrel (Σ j : f.support, Fin (f j).toNat) (Σ j : f.support, Fin (-f j).toNat)
    (fun i => i.1.1) (fun i => i.1.1) (by
      rw [sum_sig f.support (fun j => (f j).toNat) y, sum_sig f.support (fun j => (-f j).toNat) y,
        ← sub_eq_zero, ← Finset.sum_sub_distrib, ← hf]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_rhs => rw [← e j]
      rw [sub_smul, natCast_zsmul, natCast_zsmul])
  rw [Finset.card_filter, Finset.card_filter,
    sum_sig f.support (fun j => (f j).toNat) (fun j => if pole j then 1 else 0),
    sum_sig f.support (fun j => (-f j).toNat) (fun j => if pole j then 1 else 0)] at h
  have h' := congrArg (fun n : ℕ => (n : ℚ)) h
  simp only [Nat.cast_sum, nsmul_eq_mul] at h'
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h'
  refine Eq.trans ?_ h'
  refine Finset.sum_congr rfl fun j _ => ?_
  have e' : (f j : ℚ) = ((f j).toNat : ℚ) - ((-f j).toNat : ℚ) := by
    exact_mod_cast (e j).symm
  by_cases hp : pole j <;> simp [hp, e']

end PoleCountFunctional

theorem PoleCountFunctional.exE0 : ExE := by
  intro Γ _ _ A _ _ act J H x pole hx hrel
  let y : J → A := fun j => (Nat.card (H j) : ℂ)⁻¹ • ∑ g, act g (x j)
  let φ : (J →₀ ℤ) →+ A := Finsupp.liftAddHom fun j => (zmultiplesHom A) (y j)
  let π : (J →₀ ℤ) →+ ℚ :=
    Finsupp.liftAddHom fun j => (zmultiplesHom ℚ) (if pole j then (1 : ℚ) else 0)
  have hk : φ.ker ≤ π.ker := by
    intro f hf
    have hf' : φ f = 0 := hf
    have := PoleCountFunctional.key y pole hrel f (by simpa [φ, Finsupp.sum] using hf')
    show π f = 0
    simpa [π, Finsupp.sum] using this
  obtain ⟨E0, hE0⟩ := (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift φ) (QuotientAddGroup.kerLift_injective φ)
    (QuotientAddGroup.lift φ.ker π hk)
  have hy : ∀ j, E0 (y j) = if pole j then (1 : ℚ) else 0 := by
    intro j
    have := DFunLike.congr_fun hE0 (QuotientAddGroup.mk (Finsupp.single j 1))
    simpa [φ, π] using this
  let Sg : A →+ A :=
    { toFun := fun a => ∑ g, act g a
      map_zero' := by simp
      map_add' := fun a b => by simp [Finset.sum_add_distrib] }
  refine ⟨E0.comp Sg, fun g a => ?_, fun j => ?_⟩
  · show E0 (∑ h, act h (act g a)) = E0 (∑ h, act h a)
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
    simp [map_mul]
  · show E0 (∑ g, act g (x j)) = _
    have hc : (Nat.card (H j) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := H j)).ne'
    have e : ∑ g, act g (x j) = Nat.card (H j) • y j := by
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hc, one_smul]
    rw [e, map_nsmul, hy]
    by_cases hp : pole j <;> simp [hp]

end NonSolubleDescent
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent

theorem exE : ExE := PoleCountFunctional.exE0

theorem st5 (hB : Bas) (hF : Free) (hBr : BrauerInductionSolvable) : DescentFromSolvableFamily := PoleCountFunctional.delta_sum_descent_of_brauer hB hF hBr

theorem formalDescent_holds (h2 : TwistDescendsToPrimePowerSubgroup) (h3 : UniformTwistDescendsToSubgroups) (h4 : DescentFromPGroups) (h4b : FamilyFromPGroupFamilies) (h5 : DescentFromSolvableFamily) (hB : Bas) : FormalDescent := by
  intro Γ _ _ A _ _ D a ha hI hCR
  obtain ⟨χ, hχ, hχI, hP⟩ := h3 Γ A D a ha hI (h2 Γ A D a ha hI hCR)
  have hC : χ * a ∈ D.C ⊥ := D.tw _ _ hχ.1 hχ.2 _ ha
  have hIa : D.Inv ⊤ (χ * a) := fun h hh => by
    rw [map_mul, hχI h hh, hI h hh]
  obtain ⟨t, ht⟩ := h4b Γ A D _ hC hIa fun p hp =>
    h4 Γ A D _ hC hIa p hp fun P hPp => hP P ⟨p, hp, hPp⟩
  exact ⟨χ, hχ, hχI, h5 Γ A D _ hC t ht⟩

end NonSolubleDescent
end
end
