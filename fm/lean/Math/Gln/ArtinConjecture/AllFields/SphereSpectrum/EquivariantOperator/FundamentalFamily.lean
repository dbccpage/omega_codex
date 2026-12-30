import Gln.ArtinConjecture.AllFields.Chains.LocallyFiniteFunctions.FundamentalFamilies
noncomputable section
open scoped Classical
open Function ArtinSoluble.Z.K
namespace ArtinAllFields.SphereSpectrum.EquivariantOperator
open ArtinAllFields.Ch ArtinAllFields.Ch.Fn
variable {Γ H I 𝒜 : Type} [Group Γ] [Group H] [MulAction H I] [MulAction H 𝒜] (𝔉 : Fib Γ I) (α : Γ →* Equiv.Perm 𝒜) (good : Set 𝒜)

def Acts (h : H) (γ : Γ) : Prop := (∀ i, h • i = 𝔉.act γ i) ∧ ∀ x, h • x = α γ x

variable (H) in
structure IsAut : Prop where
  conj : ∀ (h : H) γ, ∃ δ, (∀ i, 𝔉.act δ (h • i) = h • 𝔉.act γ i) ∧ ∀ x, α δ (h • x) = h • α γ x
  ok : ∀ (h : H) (t : List I), 𝔉.ok (t.map (h • ·)) ↔ 𝔉.ok t
  bd : ∀ (h : H) (t : List I), 𝔉.bd (t.map (h • ·)) ↔ 𝔉.bd t
  good : ∀ h : H, ∀ x ∈ good, h • x ∈ good

def translateChain (h : H) (z : List I → ℤ) (t : List I) : ℤ := z (t.map (h⁻¹ • ·))
@[simp] theorem translateChain_one (z : List I → ℤ) : translateChain (1 : H) z = z := by ext; simp [translateChain]
theorem translateChain_mul (h k : H) (z : List I → ℤ) : translateChain (h * k) z = translateChain h (translateChain k z) := by ext; simp [translateChain, mul_smul, comp_def]
theorem translateChain_eq {h : H} {z z' : List I → ℤ} : z' = translateChain h z ↔ ∀ t : List I, z' (t.map (h • ·)) = z t :=
  ⟨fun e t => by simp [e, translateChain, comp_def], fun e => funext fun t => by simp [translateChain, ← e, comp_def]⟩

variable {𝔉 α good} {D n : ℕ} {c : List I → ℤ} {f : List 𝒜 → List I → ℤ} {a : List 𝒜}
namespace IsAut
variable (A : IsAut H 𝔉 α good)
include A

theorem del_mv (h : H) (z : List I → ℤ) (t) : del 𝔉 (translateChain h z) t = translateChain h (del 𝔉 z) t := by
  refine if_congr (by simp [A.bd]) ?_ rfl
  rw [bdry_def, bdry_def]
  exact finsum_eq_of_bijective (List.map (h⁻¹ • ·)) (MulAction.bijective h⁻¹).list_map fun u => by rw [inc_map (MulAction.injective h⁻¹)]; rfl

theorem conj_stab (h : H) {γ} (m : γ ∈ stab α a) :
    ∃ δ ∈ stab α (a.map (h • ·)), ∀ t : List I, (t.map (h • ·)).map (𝔉.act δ) = (t.map (𝔉.act γ)).map (h • ·) :=
  (A.conj h γ).imp fun δ e => ⟨by simpa [mem_stab, e.2] using m, by simp [e.1]⟩

theorem sup (h : H) (s : Fn.Sup 𝔉 (stab α a) n c) : Fn.Sup 𝔉 (stab α (a.map (h • ·))) n (translateChain h c) := by
  obtain ⟨T, hT⟩ := s.fin
  refine ⟨fun t ne => by simpa [A.ok, A.bd] using s.supp _ ne, T.image (List.map (h • ·)), fun t ne => ?_⟩
  obtain ⟨γ, m, k⟩ := hT _ ne
  obtain ⟨δ, m, e⟩ := A.conj_stab h m
  exact ⟨δ, m, Finset.mem_image.2 ⟨_, k, by rw [← e]; simp⟩⟩

theorem per (h : H) (s : 𝔉.IsPer (stab α a) n c) : 𝔉.IsPer (stab α (a.map (h • ·))) n (translateChain h c) := (A.sup h s.toSup).per fun γ m t => by
  obtain ⟨δ, m, e⟩ := A.conj_stab h⁻¹ m
  rw [translateChain, ← e]
  exact s.inv δ (by simpa [comp_def] using m) _

theorem sim (h : H) {c'} : Sim 𝔉 (stab α a) D c c' → Sim 𝔉 (stab α (a.map (h • ·))) D (translateChain h c) (translateChain h c') :=
  fun ⟨_, s, e⟩ => ⟨_, A.sup h s, fun _ => (e _).trans (A.del_mv ..).symm⟩

theorem sim_translateChain_of_odd (hf : 𝔉.IsFund D α good f) {h : H} {γ} (o : Odd n) (e : Acts 𝔉 α (h ^ n) γ) {x} (g : x ∈ good) :
    Sim 𝔉 (stab α [h • x]) D (translateChain h (f [x])) (f [h • x]) := by
  have v := hf.valid
  have g' (h : H) := A.good h x g
  have ix (h : H) := (hf.comm _ g _ (g' h)).1.1
  have fs (h : H) := (fam_sim hf.1 g (g' h)).index v (ix h)
  obtain ⟨u, w, -, pw, eq⟩ := dual_int v (hf.dual _ (g' h)) le_rfl (A.per h (hf.dual x g).1) fun t =>
    (A.del_mv ..).trans (del_eq_zero.2 (hf.dual x g).closed _)
  have s : Sim 𝔉 (stab α [h • x]) D (translateChain h (f [x])) fun t => u * f [h • x] t := ⟨w, pw.toSup, fun t => by rw [eq]; ring⟩
  have K (n : ℕ) : Sim 𝔉 (stab α [x]) D (translateChain (h ^ n) (f [x])) fun t => u ^ n * f [x] t := by
    induction n with
    | zero => simpa using Sim.refl
    | succ n ih =>
      simp only [pow_succ' h, translateChain_mul, pow_succ u, mul_assoc]
      exact ((A.sim h ih).index v (ix h)).trans v (((s.index v (ix h)).trans v ((fs h).mul v u)).mul v (u ^ n))
  specialize K n
  rw [← (translateChain_eq (z' := f [h ^ n • x])).2 fun t => by simpa [e.1, e.2] using hf.eqv γ [x] t] at K
  obtain ⟨w, sw, e⟩ := (Sim.refl.eucl v K).trans v (fs _)
  have : u ^ n - 1 = 0 := dual_uniq v (hf.dual x g) sw fun t => by rw [← e, smul_eq_mul]; ring
  obtain rfl : u = 1 := o.pow_injective (by simpa [sub_eq_zero] using this)
  simpa using s

theorem exists_fund (hf : 𝔉.IsFund D α good f) (all : ∀ γ, ∃ h : H, Acts 𝔉 α h γ) (o : Odd n) (odd : ∀ h : H, ∃ γ, Acts 𝔉 α (h ^ n) γ)
    (free : ∀ (h : H) (x : 𝒜), h • x = x → ∃ γ, Acts 𝔉 α h γ) :
    ∃ F, 𝔉.IsFund D α good F ∧ ∀ (h : H) (a : List 𝒜) (t : List I), F (a.map (h • ·)) (t.map (h • ·)) = F a t := by
  have v := hf.valid
  let p (h : H) (x : List 𝒜 × (List I → ℤ)) := (x.1.map (h • ·), translateChain h x.2)
  have p1 x : p 1 x = x := by simp [p]
  have pm γ δ x : p (γ * δ) x = p γ (p δ x) := by simp [p, translateChain_mul, mul_smul]
  let Q (x : List 𝒜 × (List I → ℤ)) w := 𝔉.IsPer (stab α x.1) (D + x.1.length) w ∧ (∀ t, del 𝔉 w t = x.2 t) ∧ (x.1 = [] → w = 0) ∧
    ∀ y, x.1 = [y] → y ∈ good ∧ Sim 𝔉 (stab α [y]) D w (f [y])
  have hQ h x w (k : Q x w) : Q (p h x) (translateChain h w) := by
    refine ⟨by simpa only [p, List.length_map] using A.per h k.1, fun t => (A.del_mv ..).trans (k.2.1 _),
      fun e => by rw [k.2.2.1 (List.map_eq_nil_iff.1 e)]; rfl, fun y e => ?_⟩
    obtain ⟨y, e', rfl⟩ := List.map_eq_singleton_iff.1 e
    obtain ⟨g, s⟩ := k.2.2.2 y e'
    exact ⟨A.good h y g, (A.sim h s).trans v (A.sim_translateChain_of_odd hf o (odd h).choose_spec g)⟩
  obtain ⟨σ, sol, hσ⟩ := eqv_choice p translateChain p1 pm translateChain_mul (fun x w => (∃ w, Q x w) → Q x w)
    (fun γ x w h ⟨w', k⟩ => hQ _ _ _ (h ⟨translateChain γ⁻¹ w', by simpa only [← pm, inv_mul_cancel, p1] using hQ γ⁻¹ _ _ k⟩)) fun x => by
      obtain ⟨w, k⟩ | k := em (∃ w, Q x w); swap
      · exact ⟨0, fun a => (k a).elim, fun _ _ => rfl⟩
      refine ⟨w, fun _ => k, fun h e => ?_⟩
      by_cases ne : x.1 = []
      · rw [k.2.2.1 ne]; rfl
      have fix := List.map_inj_left.1 ((congrArg Prod.fst e).trans (List.map_id _).symm)
      obtain ⟨γ, e⟩ := free h _ (fix _ (List.head_mem ne))
      exact (translateChain_eq.2 (by simpa only [e.1] using k.1.inv γ (mem_stab.2 fun y m => (e.2 y).symm.trans (fix y m)))).symm
  have wf := InvImage.wf (List.length (α := 𝒜)) wellFounded_lt
  obtain ⟨F, hF⟩ : ∃ F : List 𝒜 → List I → ℤ, ∀ a, F a = σ (a, fun t => cob (F · t) a) := by
    refine ⟨wf.fix (C := fun _ => List I → ℤ) fun a F => σ (a, fun t => cob (fun b => if h : b.length < a.length then F b h t else 0) a), fun a => ?_⟩
    rw [wf.fix_eq]; congr 2; exact funext fun t => cob_congr fun b _ _ => dif_pos (by omega)
  have key a : (∀ x ∈ a, x ∈ good) → Q (a, fun t => cob (F · t) a) (F a) := by
    induction a using wf.induction with | _ a ih
    intro g
    rw [hF a]
    refine sol _ ?_
    have ih b (l : b ⊆ a) (e : b.length + 1 = a.length) := ih b (show b.length < a.length by omega) fun x m => g x (l m)
    obtain rfl | ⟨x, rfl⟩ | ⟨x, y, r, ha⟩ : a = [] ∨ (∃ x, a = [x]) ∨ ∃ x y r, a = x :: y :: r := by rcases a with _ | ⟨x, _ | ⟨y, r⟩⟩ <;> simp
    · exact ⟨fun _ => 0, per_zero, by simp, fun _ => rfl, by simp⟩
    · have gx := g x (by simp)
      exact ⟨f [x], hf.per _ g, by simpa [cob_cons, (ih [] (by simp) rfl).2.2.1 rfl] using del_eq_zero.2 (hf.dual x gx).closed, by simp,
        by simpa using ⟨gx, Sim.refl⟩⟩
    have len : a.length = r.length + 2 := by simp [ha]
    have gx := g x (by simp [ha]); have gy := g y (by simp [ha])
    have ix := stab_index hf.comm g (List.mem_singleton_self x) gx
    have dx := (hf.dual x gx).mono v (stab_anti (by simp [ha])) ix
    obtain ⟨pz, dz⟩ := per_cob (f := F) (Δ := stab α a) (n := D + r.length + 1) (a := a) v fun b l e => by
      obtain ⟨y, m⟩ := List.exists_mem_of_length_pos (l := b) (by omega)
      rw [show D + r.length + 1 = D + b.length by omega]
      exact per_mono v (ih b l e).1 (stab_anti l) (stab_index hf.comm g m (g y (l m)))
    obtain ⟨u, w, o, pw, e⟩ := dual_int v dx (Nat.le_add_right _ _) pz fun t => by
      rw [dz]; exact (cob_congr fun b l e => (ih b l e).2.1 t).trans cob_cob
    suffices u = 0 from ⟨w, by dsimp only; rw [len]; exact pw, fun t => by simp [e, this], by simp [ha], by simp [ha]⟩
    rcases r with _ | _; swap; exact o (by simp)
    have du z (m : z ∈ a) := ((ih [z] (by simpa) len.symm).2.2.2 z rfl).2
    obtain ⟨w', s, e'⟩ := (((du y (by simp [ha])).trans v (fam_sim hf.1 gx gy)).index v (stab_index hf.comm g (List.mem_singleton_self y) gy)).eucl v
      ((du x (by simp [ha])).index v ix)
    refine dual_uniq v dx (s.sub pw.toSup) fun t => ?_
    rw [(s.lf v).del_sub (pw.toSup.lf v), ← e', eq_sub_iff_add_eq, smul_eq_mul, ← e]; simp [ha, cob_cons]
  have eqv (h : H) (a : List 𝒜) : F (a.map (h • ·)) = translateChain h (F a) := by
    induction a using wf.induction with | _ a ih
    rw [hF a, hF (a.map _), ← hσ]
    exact congrArg σ (Prod.ext rfl (funext fun t => (cob_map _ _ _).trans (cob_congr fun b _ _ => congrFun (ih b (show b.length < a.length by omega)) t)))
  have nil := (key [] (by simp)).2.2.1 rfl
  refine ⟨F, ⟨⟨v, hf.good_act, hf.comm, nil, fun a g => (key a g).1, fun γ a => ?_, fun a g t x y => (del_eq x y).symm.trans ((key a g).2.1 t)⟩,
    fun x g => ?_⟩, fun h a => translateChain_eq.1 (eqv h a)⟩
  · obtain ⟨h, e⟩ := all γ
    simpa only [e.1, e.2] using translateChain_eq.1 (eqv h a)
  · have k := key [x] (by simpa)
    exact dual_sim v (hf.dual x g) k.1 (by simpa [cob_cons, nil] using k.2.1) (k.2.2.2 x rfl).2

end IsAut

theorem exists_fund_semi [MulDistribMulAction H Γ] (hf : 𝔉.IsFund D α good f) (o : Odd (Nat.card H))
    (ci : ∀ (h : H) γ i, h • 𝔉.act γ i = 𝔉.act (h • γ) (h • i)) (ca : ∀ (h : H) γ x, h • α γ x = α (h • γ) (h • x))
    (ok : ∀ (h : H) (t : List I), 𝔉.ok (t.map (h • ·)) ↔ 𝔉.ok t) (bd : ∀ (h : H) (t : List I), 𝔉.bd (t.map (h • ·)) ↔ 𝔉.bd t)
    (gd : ∀ h : H, ∀ x ∈ good, h • x ∈ good) (κ : 𝒜 → H) (hκ : ∀ γ (h : H) x, κ (α γ (h • x)) = h * κ x) :
    ∃ F, 𝔉.IsFund D α good F ∧ ∀ (h : H) (a : List 𝒜) (t : List I), F (a.map (h • ·)) (t.map (h • ·)) = F a t := by
  have v := hf.valid
  let B := Γ ⋊[MulDistribMulAction.toMulAut H Γ] H
  let _ : MulAction B I :=
    { smul b i := 𝔉.act b.left (b.right • i)
      one_smul i := (v.act_one _).trans (one_smul H i)
      mul_smul b c i := show 𝔉.act _ _ = 𝔉.act _ (b.right • 𝔉.act _ _) by simp [B, ci, v.act_mul, mul_smul] }
  let _ : MulAction B 𝒜 :=
    { smul b i := α b.left (b.right • i)
      one_smul i := show α _ _ = _ by simp [B]
      mul_smul b c i := show α _ _ = α _ (b.right • α _ _) by simp [B, ca, mul_smul] }
  have ei (b : B) (i : I) : b • i = 𝔉.act b.left (b.right • i) := rfl
  have ea (b : B) (i : 𝒜) : b • i = α b.left (b.right • i) := rfl
  have el (b : B) (t : List I) : t.map (b • ·) = (t.map (b.right • ·)).map (𝔉.act b.left) := by simp [ei]
  have ac (b : B) (e : b.right = 1) : Acts 𝔉 α b b.left := by simp [Acts, ei, ea, e]
  have A : IsAut B 𝔉 α good := ⟨fun b γ => ⟨b.left * b.right • γ * b.left⁻¹, by simp [ei, ci, ← v.act_mul], by simp [ea, ca]⟩,
    fun b t => by rw [el, ok_map_act_iff v, ok], fun b t => by rw [el, bd_mv v, bd], fun b x g => hf.good_act _ _ (gd _ x g)⟩
  refine (A.exists_fund hf (fun γ => ⟨.inl γ, ac _ rfl⟩) o (fun b => ⟨_, ac _ ((map_pow SemidirectProduct.rightHom b _).trans pow_card_eq_one')⟩)
    fun b x e => ⟨_, ac b (by simpa [ea, hκ] using congrArg κ e)⟩).imp fun F k => ⟨k.1, fun h => ?_⟩
  simpa [ei, ea, v.act_one] using k.2 (.inr h)

end ArtinAllFields.SphereSpectrum.EquivariantOperator
