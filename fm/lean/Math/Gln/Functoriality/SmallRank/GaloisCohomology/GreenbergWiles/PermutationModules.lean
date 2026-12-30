import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.GroupRingModules
section

open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace ContinuousAuxiliaryCharacter
variable {Γ : Type} [Group Γ]

section Ad
variable {M : Type} [AddCommGroup M]
def GroupRingModuleOfRep (_ρ : Γ →* Module.End ℤ M) : Type := M
variable (ρ : Γ →* Module.End ℤ M)
instance : AddCommGroup (GroupRingModuleOfRep ρ) := inferInstanceAs (AddCommGroup M)
instance : Module (IntegralGroupRing₂ Γ) (GroupRingModuleOfRep ρ) :=
  Module.compHom M (MonoidAlgebra.lift ℤ (Module.End ℤ M) Γ ρ).toRingHom
variable {ρ}
def GroupRingModuleOfRep.val (x : GroupRingModuleOfRep ρ) : M := x
def GroupRingModuleOfRep.mk (ρ : Γ →* Module.End ℤ M) (m : M) : GroupRingModuleOfRep ρ := m
theorem GroupRingModuleOfRep.val_mk (m : M) : (GroupRingModuleOfRep.mk ρ m).val = m := rfl
theorem GroupRingModuleOfRep.mk_val (x : GroupRingModuleOfRep ρ) : GroupRingModuleOfRep.mk ρ x.val = x := rfl
theorem GroupRingModuleOfRep.ext {x y : GroupRingModuleOfRep ρ} (h : x.val = y.val) : x = y := h
theorem GroupRingModuleOfRep.val_add (x y : GroupRingModuleOfRep ρ) : (x + y).val = x.val + y.val := rfl
theorem GroupRingModuleOfRep.val_zero : (0 : GroupRingModuleOfRep ρ).val = 0 := rfl
theorem GroupRingModuleOfRep.val_zsmul (n : ℤ) (x : GroupRingModuleOfRep ρ) : (n • x).val = n • x.val := rfl
theorem GroupRingModuleOfRep.val_sum {I : Type} (s : Finset I) (f : I → GroupRingModuleOfRep ρ) : (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum (AddMonoidHom.id M) _ _
theorem GroupRingModuleOfRep.val_smul (g : Γ) (x : GroupRingModuleOfRep ρ) : (o g • x).val = ρ g x.val := by
  change MonoidAlgebra.lift ℤ (Module.End ℤ M) Γ ρ (MonoidAlgebra.of ℤ Γ g) x = _
  rw [MonoidAlgebra.lift_of]; rfl
instance [Module.Finite ℤ M] : Module.Finite ℤ (GroupRingModuleOfRep ρ) := inferInstanceAs (Module.Finite ℤ M)
instance [Module.Finite ℤ M] : Module.Finite (IntegralGroupRing₂ Γ) (GroupRingModuleOfRep ρ) :=
  Module.Finite.of_restrictScalars_finite ℤ (IntegralGroupRing₂ Γ) (GroupRingModuleOfRep ρ)
end Ad

section Fn
variable (Y : Type) [MulAction Γ Y]
def perm : Γ →* Module.End ℤ (Y → ℤ) where
  toFun g := { toFun := fun f u => f (g⁻¹ • u), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_one' := by ext f u; simp
  map_mul' g h := by ext f u; simp [mul_smul]
abbrev Fn : Type := GroupRingModuleOfRep (perm (Γ := Γ) Y)
variable {Y}
theorem Fn.smul (g : Γ) (f : Fn (Γ := Γ) Y) (u : Y) : (o g • f).val u = f.val (g⁻¹ • u) := by
  rw [GroupRingModuleOfRep.val_smul]; rfl
def dl (w : Y) : Fn (Γ := Γ) Y := GroupRingModuleOfRep.mk _ (Pi.single w 1)
theorem delta_val₃ (w u : Y) : (dl (Γ := Γ) w).val u = if u = w then 1 else 0 := by
  simp [dl, GroupRingModuleOfRep.val_mk, Pi.single_apply]
theorem of_smul_delta (g : Γ) (w : Y) : o g • dl (Γ := Γ) w = dl (g • w) := GroupRingModuleOfRep.ext <| funext fun u => by
  rw [Fn.smul, delta_val₃, delta_val₃]
  exact if_congr ⟨fun h => by rw [← h, smul_inv_smul], fun h => by rw [h, inv_smul_smul]⟩ rfl rfl
theorem fn_eq [Fintype Y] (f : Fn (Γ := Γ) Y) : f = ∑ u, f.val u • dl u := GroupRingModuleOfRep.ext <| funext fun u => by
  rw [GroupRingModuleOfRep.val_sum, Finset.sum_apply, Finset.sum_eq_single u]
  · simp [GroupRingModuleOfRep.val_zsmul, delta_val₃]
  · intro b _ hb; simp [GroupRingModuleOfRep.val_zsmul, delta_val₃, Ne.symm hb]
  · simp
instance [Finite Y] : Module.Finite ℤ (Fn (Γ := Γ) Y) := inferInstanceAs (Module.Finite ℤ (GroupRingModuleOfRep _))
end Fn

section Add
variable [Fintype Γ] {h : ModuleCat.{0} (IntegralGroupRing₂ Γ) → ℤ}
variable {X Y Z : Type} [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y]
  [AddCommGroup Z] [Module (IntegralGroupRing₂ Γ) Z]

theorem add_fin (hh : Add h) [Finite X] : h (ModuleCat.of _ X) = 0 := hh.2 (ModuleCat.of _ X) ‹_›

theorem add_inj (hh : Add h) [Module.Finite (IntegralGroupRing₂ Γ) Y] (f : X →ₗ[IntegralGroupRing₂ Γ] Y) (hf : Function.Injective f)
    (hq : Finite (Y ⧸ LinearMap.range f)) : h (ModuleCat.of _ Y) = h (ModuleCat.of _ X) := by
  rw [hh.1 (ModuleCat.of _ X) (ModuleCat.of _ Y) (ModuleCat.of _ (Y ⧸ LinearMap.range f)) f
    (LinearMap.range f).mkQ inferInstance hf (LinearMap.exact_map_mkQ_range f)
    (Submodule.mkQ_surjective _), hh.2 (ModuleCat.of _ (Y ⧸ LinearMap.range f)) hq, add_zero]

theorem add_iso (hh : Add h) [Module.Finite (IntegralGroupRing₂ Γ) Y] (e : X ≃ₗ[IntegralGroupRing₂ Γ] Y) :
    h (ModuleCat.of _ X) = h (ModuleCat.of _ Y) := by
  refine (add_inj hh e.toLinearMap e.injective ?_).symm
  rw [LinearEquiv.range]
  exact Finite.of_subsingleton

theorem add_prod (hh : Add h) [Module.Finite (IntegralGroupRing₂ Γ) X] [Module.Finite (IntegralGroupRing₂ Γ) Y] :
    h (ModuleCat.of _ (X × Y)) = h (ModuleCat.of _ X) + h (ModuleCat.of _ Y) :=
  hh.1 (ModuleCat.of _ X) (ModuleCat.of _ (X × Y)) (ModuleCat.of _ Y) (LinearMap.inl _ _ _)
    (LinearMap.snd _ _ _) inferInstance LinearMap.inl_injective
    (fun y => ⟨fun hy => ⟨y.1, Prod.ext rfl hy.symm⟩, by rintro ⟨x, rfl⟩; rfl⟩)
    LinearMap.snd_surjective

theorem add_pi (hh : Add h) (I : Type) [Fintype I] : ∀ (M : I → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module (IntegralGroupRing₂ Γ) (M i)] [∀ i, Module.Finite (IntegralGroupRing₂ Γ) (M i)],
    h (ModuleCat.of _ (∀ i, M i)) = ∑ i, h (ModuleCat.of _ (M i)) := by
  refine Fintype.induction_empty_option (P := fun I _ => ∀ (M : I → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module (IntegralGroupRing₂ Γ) (M i)] [∀ i, Module.Finite (IntegralGroupRing₂ Γ) (M i)],
    h (ModuleCat.of _ (∀ i, M i)) = ∑ i, h (ModuleCat.of _ (M i))) ?_ ?_ ?_ I
  · intro α β _ e ih M _ _ _
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [← add_iso hh (LinearEquiv.piCongrLeft (IntegralGroupRing₂ Γ) M e), ih (fun a => M (e a))]
    exact Equiv.sum_comp e (fun b => h (ModuleCat.of _ (M b)))
  · intro M _ _ _
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact add_fin hh
  · intro α _ ih M _ _ _
    rw [add_iso hh (LinearEquiv.piOptionEquivProd (R := IntegralGroupRing₂ Γ) (M := M)), add_prod hh,
      ih (fun a => M (some a)), Fintype.sum_option]
end Add

end ContinuousAuxiliaryCharacter
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll
variable {Γ : Type} [Group Γ] [Fintype Γ] {𝔅 Cb Kx : Type} [AddCommGroup 𝔅]
  [Module (IntegralGroupRing₂ Γ) 𝔅] [AddCommGroup Cb] [Module (IntegralGroupRing₂ Γ) Cb] [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx]
  {l : ℕ} {C : Submodule (IntegralGroupRing₂ Γ) Cb} {d : Cb →ₗ[IntegralGroupRing₂ Γ] 𝔅} {ι : Kx →ₗ[IntegralGroupRing₂ Γ] Cb} {m n : ℕ} {A : Type}
  [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] {φ₀ : (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] 𝔅} {c : A →ₗ[IntegralGroupRing₂ Γ] C}
  {φ : A →ₗ[IntegralGroupRing₂ Γ] (Fin m → IntegralGroupRing₂ Γ)} {π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A}
  {M G : Type} [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M] [AddCommGroup G] [Module (IntegralGroupRing₂ Γ) G]
  {H Ω : Type} [Group H] [AddCommGroup Ω] [DistribMulAction H Ω] {p : H →* Γ} {κ : Kx →+ Ω}
  {ε : G →ₗ[IntegralGroupRing₂ Γ] M}

def Rel (d : Cb →ₗ[IntegralGroupRing₂ Γ] 𝔅) (ι : Kx →ₗ[IntegralGroupRing₂ Γ] Cb) (φ₀ : (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] 𝔅)
    (c : A →ₗ[IntegralGroupRing₂ Γ] C) (φ : A →ₗ[IntegralGroupRing₂ Γ] (Fin m → IntegralGroupRing₂ Γ)) (π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A)
    (p : H →* Γ) (κ : Kx →+ Ω) (ε : G →ₗ[IntegralGroupRing₂ Γ] M) (z : M →ₗ[IntegralGroupRing₂ Γ] Q Γ l (Fin n → IntegralGroupRing₂ Γ))
    (Φ : H → M →+ Ω) : Prop :=
  ∃ (zt : G →ₗ[IntegralGroupRing₂ Γ] (Fin n → IntegralGroupRing₂ Γ)) (f : G →ₗ[IntegralGroupRing₂ Γ] (Fin m → IntegralGroupRing₂ Γ)) (y : G →ₗ[IntegralGroupRing₂ Γ] Cb)
    (lam : G →+ Ω), (∀ g, mq Γ l _ (zt g) = z (ε g)) ∧ (∀ g, l • f g = φ (π (zt g))) ∧
    (∀ g, d (y g) = φ₀ (f g)) ∧
    (∀ g, ε g = 0 → ∃ p₁ b, zt g = l • p₁ ∧ ι b = c (π p₁) - y g ∧ lam g = κ b) ∧
    ∀ h g, Φ h (ε g) = h • lam (o (p h)⁻¹ • g) - lam g

def cob (M Ω : Type) [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M] [AddCommGroup Ω] [DistribMulAction H Ω]
    (p : H →* Γ) : (M →+ Ω) →+ (H → M →+ Ω) :=
  AddMonoidHom.mk' (fun μ h => AddMonoidHom.mk' (fun x => h • μ (o (p h)⁻¹ • x) - μ x)
    fun a b => by simp only [smul_add, map_add]; abel) fun a b => by
      ext h x; simp only [AddMonoidHom.mk'_apply, Pi.add_apply, AddMonoidHom.add_apply, smul_add]
      abel
omit [Fintype Γ] in
theorem cob_apply (μ : M →+ Ω) (h : H) (x : M) :
    cob M Ω p μ h x = h • μ (o (p h)⁻¹ • x) - μ x := rfl

variable {z z' : M →ₗ[IntegralGroupRing₂ Γ] Q Γ l (Fin n → IntegralGroupRing₂ Γ)} {Φ Φ' : H → M →+ Ω}

omit [Fintype Γ] in
theorem Rel.sub (h : Rel d ι φ₀ c φ π p κ ε z Φ) (h' : Rel d ι φ₀ c φ π p κ ε z' Φ') :
    Rel d ι φ₀ c φ π p κ ε (z - z') (Φ - Φ') := by
  obtain ⟨zt, f, y, lam, a1, a2, a3, a4, a5⟩ := h
  obtain ⟨zt', f', y', lam', b1, b2, b3, b4, b5⟩ := h'
  refine ⟨zt - zt', f - f', y - y', lam - lam', fun g => by
    simp only [LinearMap.sub_apply, map_sub, a1, b1], fun g => by simp [smul_sub, a2, b2],
    fun g => by simp [a3, b3], fun g hg => ?_, fun h g => ?_⟩
  · obtain ⟨q, b, e1, e2, e3⟩ := a4 g hg
    obtain ⟨q', b', e1', e2', e3'⟩ := b4 g hg
    exact ⟨q - q', b - b', by simp [e1, e1', smul_sub, -nsmul_eq_mul],
      by simp [e2, e2']; abel, by simp [e3, e3']⟩
  · simp only [Pi.sub_apply, AddMonoidHom.sub_apply, a5, b5, smul_sub]; abel

omit [Fintype Γ] in
theorem Rel.cob (h : Rel d ι φ₀ c φ π p κ ε z Φ) (μ : M →+ Ω) :
    Rel d ι φ₀ c φ π p κ ε z (Φ + cob M Ω p μ) := by
  obtain ⟨zt, f, y, lam, a1, a2, a3, a4, a5⟩ := h
  refine ⟨zt, f, y, lam + μ.comp ε.toAddMonoidHom, a1, a2, a3, fun g hg => ?_, fun h g => ?_⟩
  · obtain ⟨q, b, e1, e2, e3⟩ := a4 g hg
    exact ⟨q, b, e1, e2, by simp [e3, hg]⟩
  · simp [a5, cob_apply]; abel

omit [Fintype Γ] in
theorem Rel.mem (h : Rel d ι φ₀ c φ π p κ ε z Φ) (hl : l ≠ 0) (hM : ∀ x : M, l • x = 0)
    (hε : Function.Surjective ε) :
    (∀ g h m, Φ (g * h) m = Φ g m + g • Φ h (o (p g)⁻¹ • m)) ∧ (∀ g m, l • Φ g m = 0) ∧
      ∀ x, ∃ (α : Ω) (a : Kx) (q : Fin n → IntegralGroupRing₂ Γ) (y : Cb), l • α = κ a ∧ ι a = c (π q) - l • y ∧
        (∀ g, p g = 1 → Φ g x = g • α - α) ∧ mq Γ l _ q = z x := by
  obtain ⟨zt, f, y, lam, a1, a2, a3, a4, a5⟩ := h
  refine ⟨fun g h x => ?_, fun g x => by rw [← map_nsmul, hM, map_zero], fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := hε x
    rw [← ε.map_smul, a5, a5, a5, oo, smul_sub, mul_smul g h, map_mul p, mul_inv_rev]; abel
  · obtain ⟨x, rfl⟩ := hε x
    obtain ⟨q, b, e1, e2, e3⟩ := a4 (l • x) (by rw [map_nsmul, hM])
    rw [map_nsmul] at e1 e2 e3
    obtain rfl := pi_groupRing_nsmul_cancel hl e1
    exact ⟨lam x, b, _, y x, e3, e2, fun g hg => by rw [a5, hg, inv_one, o1], a1 x⟩

omit [Fintype Γ] in
theorem exists_linear_of_equivariant (hp : Function.Surjective p) (hκ : Function.Injective κ)
    (hκe : ∀ g a, κ (o (p g) • a) = g • κ a)
    (hfix : ∀ ω : Ω, (∀ g, p g = 1 → g • ω = ω) → ω ∈ κ.range) (lam : G →+ Ω)
    (h : ∀ h g, h • lam (o (p h)⁻¹ • g) = lam g) : ∃ b : G →ₗ[IntegralGroupRing₂ Γ] Kx, ∀ g, κ (b g) = lam g := by
  obtain ⟨b, hb⟩ := fac κ.toIntLinearMap hκ lam.toIntLinearMap fun g =>
    hfix _ fun k hk => by have := h k g; rwa [hk, inv_one, o1] at this
  have hb' : ∀ g, κ (b g) = lam g := hb
  refine ⟨mkLin b.toAddMonoidHom fun γ x => hκ ?_, hb'⟩
  obtain ⟨k, rfl⟩ := hp γ
  rw [hκe, LinearMap.toAddMonoidHom_coe, hb', hb', ← h k, io]

theorem Rel.zero (hT : Tate l Γ C d ι) (hR : Res l C d φ₀ c φ π) (hM : ∀ x : M, l • x = 0)
    (hε : Function.Surjective ε) (hp : Function.Surjective p) (hκ : Function.Injective κ)
    (hκe : ∀ g a, κ (o (p g) • a) = g • κ a)
    (hfix : ∀ ω : Ω, (∀ g, p g = 1 → g • ω = ω) → ω ∈ κ.range)
    (h : Rel d ι φ₀ c φ π p κ ε z 0) : z ∈ (post M (q1 l π)).range := by
  have hl := hT.prime.ne_zero
  obtain ⟨zt, f, y, lam, a1, a2, a3, a4, a5⟩ := h
  obtain ⟨b, hb⟩ := exists_linear_of_equivariant hp hκ hκe hfix lam fun h g => sub_eq_zero.1 (a5 h g).symm
  have k1 : ∀ g, ε g = 0 → ∃ q, zt g = l • q ∧ y g + ι (b g) = c (π q) := fun g hg => by
    obtain ⟨q, b', e1, e2, e3⟩ := a4 g hg
    exact ⟨q, e1, by rw [hκ ((hb g).trans e3), e2]; abel⟩
  have k2 : ∀ g, l • (y g + ι (b g)) = c (π (zt g)) := fun g => by
    obtain ⟨q, e1, e2⟩ := k1 (l • g) (by rw [map_nsmul, hM])
    rw [map_nsmul] at e1
    rw [pi_groupRing_nsmul_cancel hl e1, ← e2]; simp
  obtain ⟨w, hw⟩ := hR.exists_lift_of_compatible_pair (y + ι ∘ₗ b) f
    (fun g => hT.tfC _ ((k2 g).symm ▸ (c _).2)) fun g => by simp [hT.ker, a3]
  obtain ⟨t, ht⟩ := desc ε hε (m1 l π ∘ₗ (zt.prod w).codRestrict (S1 l π) fun g => mem_S1.2
    (hR.ext ((k2 g).symm.trans (by simp [hw])) (by simp [hw, ← a2]))) fun g hg => by
      obtain ⟨q, e1, e2⟩ := k1 g hg
      refine m1_zero.2 ⟨q, e1.symm, hR.ext (e2.symm.trans (hw g).1.symm) ?_⟩
      exact (pi_groupRing_nsmul_cancel hl (by rw [a2, e1, map_nsmul, map_nsmul])).trans (hw g).2.symm
  refine ⟨t, LinearMap.ext fun x => ?_⟩
  obtain ⟨x, rfl⟩ := hε x
  exact (congrArg (q1 l π) (ht x)).trans (a1 x)

theorem rel_ex [Module.Projective (IntegralGroupRing₂ Γ) G] (hT : Tate l Γ C d ι) (hR : Res l C d φ₀ c φ π)
    (hM : ∀ x : M, l • x = 0) (hε : Function.Surjective ε)
    (hκe : ∀ g a, κ (o (p g) • a) = g • κ a) (hdiv : ∀ a, ∃ ω : Ω, l • ω = κ a)
    (hz : ∀ x, qm l (φ ∘ₗ π) (z x) = 0) : ∃ Φ, Rel d ι φ₀ c φ π p κ ε z Φ := by
  have hl := hT.prime.ne_zero
  have := Fact.mk hT.prime
  obtain ⟨zt, a1⟩ := lift (mq Γ l _) (z ∘ₗ ε) fun g => mq_surjective _
  obtain ⟨f, a2⟩ := lift (l • LinearMap.id) (φ ∘ₗ π ∘ₗ zt) fun g =>
    mq_eq_zero_iff.1 ((quotientMapModEll_mk (φ ∘ₗ π) (zt g)).symm.trans (by rw [a1]; exact hz _))
  replace a2 : ∀ g, l • f g = φ (π (zt g)) := a2
  obtain ⟨y₀, b1⟩ := lift d (φ₀ ∘ₗ f) fun g => hT.tfB _ ⟨c (π (zt g)), by
    rw [hR.sq, ← a2, map_nsmul]; rfl⟩
  replace b1 : ∀ g, d (y₀ g) = φ₀ (f g) := b1
  obtain ⟨s, hs⟩ := lift (ι.coprod (l • (LinearMap.ker d).subtype))
    (C.subtype ∘ₗ c ∘ₗ π ∘ₗ zt - l • y₀) fun g => by
      obtain ⟨a, c', h1, h2⟩ := hT.div (c (π (zt g)) - l • y₀ g) (by
        rw [map_sub, map_nsmul, b1, hR.sq, ← a2, map_nsmul, sub_self])
      exact ⟨(a, ⟨c', h1⟩), h2.symm⟩
  replace hs : ∀ g, ι (s g).1 + l • ((s g).2 : Cb) = c (π (zt g)) - l • y₀ g := hs
  let y := y₀ + (LinearMap.ker d).subtype ∘ₗ LinearMap.snd _ _ _ ∘ₗ s
  have hy : ∀ g, y g = y₀ g + (s g).2 := fun g => rfl
  have a3 : ∀ g, d (y g) = φ₀ (f g) := fun g => by rw [hy, map_add, b1, (s g).2.2, add_zero]
  obtain ⟨q, hq⟩ := fac (l • LinearMap.id) (fun a b e => pi_groupRing_nsmul_cancel hl e)
    (zt ∘ₗ (LinearMap.ker ε).subtype) fun g => mq_eq_zero_iff.1 ((a1 _).trans (by
      have : ε g = 0 := g.2
      simp [this]))
  replace hq : ∀ g, l • q g = zt g := hq
  obtain ⟨b, hb⟩ := fac ι hT.inj (C.subtype ∘ₗ c ∘ₗ π ∘ₗ q - y ∘ₗ (LinearMap.ker ε).subtype)
    fun g => by
      refine hT.tf (c (π (q g)) - y g) (s g).1 ?_ ?_
      · rw [map_sub, a3, hR.sq, sub_eq_zero]
        exact congrArg _ (pi_groupRing_nsmul_cancel hl (by rw [a2, ← hq, map_nsmul, map_nsmul]))
      · rw [eq_sub_of_add_eq (hs g), ← hq, hy]; simp [smul_sub, sub_sub, -nsmul_eq_mul]
  replace hb : ∀ g, ι (b g) = c (π (q g)) - y g := hb
  obtain ⟨lam, hlam⟩ := extA hM ε.toAddMonoidHom hε (κ.comp (AddMonoidHom.mk'
    (fun g => b ⟨g.1, g.2⟩) fun x y => (map_add b _ _))) fun g => hdiv _
  replace hlam : ∀ g : LinearMap.ker ε, lam g = κ (b g) := fun g => hlam ⟨g.1, g.2⟩
  choose Φ hΦ using fun h : H => exists_addMonoidHom_factor_of_surjective ε.toAddMonoidHom hε (cob G Ω p lam h) fun g hg => by
    have e1 := hlam ⟨g, hg⟩
    have e2 := hlam (o (p h)⁻¹ • ⟨g, hg⟩)
    rw [map_smul] at e2
    rw [cob_apply, sub_eq_zero]
    exact (congrArg (h • ·) e2).trans (by rw [← hκe, oi, e1])
  exact ⟨Φ, zt, f, y, lam, a1, a2, a3,
    fun g hg => ⟨q ⟨g, hg⟩, b ⟨g, hg⟩, (hq ⟨g, hg⟩).symm, hb _, hlam ⟨g, hg⟩⟩, hΦ⟩
end PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll
end
end
section

open scoped Classical
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
open AbstractTraceModEll

theorem AbstractTraceModEll.finite_range_cob_and_card_le {Γ : Type} [Group Γ] {Kx M H Ω : Type} [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx]
    [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M] [Finite M] [Group H] [AddCommGroup Ω] [DistribMulAction H Ω]
    {p : H →* Γ} {κ : Kx →+ Ω} {l : ℕ} [Fact l.Prime] [Finite (M →ₗ[IntegralGroupRing₂ Γ] Kx)]
    (hM : ∀ x : M, l • x = 0) (hp : Function.Surjective p) (hκ : Function.Injective κ)
    (hκe : ∀ g a, κ (o (p g) • a) = g • κ a)
    (hfix : ∀ ω : Ω, (∀ g, p g = 1 → g • ω = ω) → ω ∈ κ.range)
    (hc : Nat.card {ω : Ω // l • ω = 0} = l) : Finite (cob M Ω p).range ∧
      Nat.card M ≤ Nat.card (M →ₗ[IntegralGroupRing₂ Γ] Kx) * Nat.card (cob M Ω p).range := by
  let K : AddSubgroup Ω := (nsmulAddMonoidHom l).ker
  have hK : Nat.card K = l := hc
  have : Finite K := Nat.finite_of_card_ne_zero (hK ▸ (Fact.out : l.Prime).ne_zero)
  have : Finite (M →+ K) := finHom
  have : Finite (M →+ Ω) := Finite.of_injective
    (fun μ : M →+ Ω => μ.codRestrict K fun x => by
      change l • μ x = 0
      rw [← map_nsmul, hM, map_zero])
    fun a b e => AddMonoidHom.ext fun x => congrArg Subtype.val (DFunLike.congr_fun e x)
  let e : ZMod l ≃+ K := addEquivOfPrimeCardEq (Nat.card_zmod l) hK
  have a1 : Nat.card (M →+ ZMod l) ≤ Nat.card (M →+ Ω) := Nat.card_le_card_of_injective
    (fun ξ => K.subtype.comp (e.toAddMonoidHom.comp ξ)) fun a b h => AddMonoidHom.ext fun x =>
      e.injective (Subtype.ext (DFunLike.congr_fun h x))
  choose b hb using fun μ : (cob M Ω p).ker => exists_linear_of_equivariant hp hκ hκe hfix μ.1 fun h x =>
    sub_eq_zero.1 (DFunLike.congr_fun (congrFun μ.2 h) x)
  refine ⟨Finite.of_surjective _ (cob M Ω p).rangeRestrict_surjective, ?_⟩
  rw [card_dual hM, card_eq_card_ker_mul_card_range₂ (cob M Ω p)] at a1
  exact a1.trans (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective b fun x y h =>
    Subtype.ext (AddMonoidHom.ext fun g => by rw [← hb, ← hb, h])))

theorem AbstractTraceModEll.arith {S K U F L P₁ P₀ M a b i x B : ℕ} (c1 : F * L = K * U) (c2 : S ≤ K)
    (c3 : P₀ ≤ a * b * U) (c5 : a ≤ i) (c6 : P₁ = x * i) (hc : F * P₁ = P₀ * M) (cB : M ≤ x * B)
    (h1 : 0 < P₁) (h2 : 0 < U) : S ≤ L * (b * B) := by
  have key : F ≤ U * (b * B) := by
    refine Nat.le_of_mul_le_mul_right ?_ h1
    rw [hc, c6]
    calc _ ≤ _ := Nat.mul_le_mul (c3.trans (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ c5))) cB
      _ = _ := by ring
  refine c2.trans (Nat.le_of_mul_le_mul_right ?_ h2)
  rw [← c1]
  calc _ ≤ _ := Nat.mul_le_mul_right _ key
    _ = _ := by ring

theorem algebraicDualityBound_of_nakayamaRim_cartan_euler₂ (h1 : T.NakayamaRimKernel) (h2 : T.Cartan) (h3 : T.Euler) : T.AlgebraicGreenbergWilesBound := by
  intro l Γ _ _ 𝔅 Cb Kx _ _ _ _ _ _ C d ι M _ _ _ H Ω I _ _ _ _ p κ ψ L hT hM hp hκ hκe hfix hdiv
    hcard _ Sel
  obtain ⟨m, n, A, _, _, φ₀, c, φ, π, h, hc⟩ := setup h1 h2 h3 hT M hM
  have := Fact.mk hT.prime
  have hl := hT.prime.ne_zero
  have := h.fin
  have := fin_Q (Γ := Γ) (X := Fin m → IntegralGroupRing₂ Γ) hl
  have := fin_Q (Γ := Γ) (X := Fin n → IntegralGroupRing₂ Γ) hl
  have : Finite (M →ₗ[IntegralGroupRing₂ Γ] P1 l π) := finite_groupRing_linearMap
  have : Finite (P1 l π →ₗ[IntegralGroupRing₂ Γ] M) := finite_groupRing_linearMap
  have : Finite (Q Γ l (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M) := finite_groupRing_linearMap
  have : Finite (M →ₗ[IntegralGroupRing₂ Γ] Q Γ l (Fin n → IntegralGroupRing₂ Γ)) := finite_groupRing_linearMap
  have : Finite (Q Γ l (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M) := finite_groupRing_linearMap
  obtain ⟨kq, fK⟩ := card_ker_post_eq_card_hom hT h hM
  have := fK inferInstance
  obtain ⟨fB, cB⟩ := finite_range_cob_and_card_le hM hp hκ hκe hfix hcard
  have : Module.Finite (IntegralGroupRing₂ Γ) M := Module.Finite.of_finite
  obtain ⟨s, ε, hε⟩ := Module.Finite.exists_fin' (IntegralGroupRing₂ Γ) M
  obtain ⟨T, hT'⟩ := exT M hM
  obtain ⟨B0, hB0⟩ := exP hT' (satisfiesHigman_quotient_ell (l := l) (satisfiesHigman_fin_pi_groupRing (Γ := Γ) n))
  obtain ⟨BF, hBF⟩ := exP hT' (satisfiesHigman_quotient_ell (l := l) (satisfiesHigman_fin_pi_groupRing (Γ := Γ) m))
  choose ψb hψb using fun i => descQ (Γ := Γ) (l := l) (fun z : ZMod l => by simp)
    ((ψ i).comp (c ∘ₗ π).toAddMonoidHom)
  replace hψb : ∀ i q, ψb i (mq Γ l _ q) = ψ i (c (π q)) := hψb
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ((Q Γ l (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M) × ∀ i, L i) →+
      (Q Γ l (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M),
      ∀ x, Θ x = x.1 ∘ₗ qm l (φ ∘ₗ π) - ∑ i, Nr Γ (rk hM (ψb i) (x.2 i)) :=
    ⟨AddMonoidHom.mk' (fun x => x.1 ∘ₗ qm l (φ ∘ₗ π) - ∑ i, Nr Γ (rk hM (ψb i) (x.2 i)))
      fun a b => LinearMap.ext fun x => by
        simp [Nr_apply, rk, Finset.sum_add_distrib]; abel, fun _ => rfl⟩
  have c1 := card_eq_card_ker_mul_card_range₂ Θ
  rw [Nat.card_prod, Nat.card_pi] at c1
  choose mm hmm1 hmm2 using fun x : Sel => x.2
  choose t ht using fun x : Sel => descQL hM (x.1 ∘ₗ φ₀)
  let J : Sel → Θ.ker := fun x => ⟨(t x, fun i => ⟨mm x i, hmm1 x i⟩), LinearMap.ext fun q => by
    obtain ⟨q, rfl⟩ := mq_surjective q
    rw [hΘ, LinearMap.sub_apply, LinearMap.comp_apply, quotientMapModEll_mk, ht, LinearMap.comp_apply,
      LinearMap.comp_apply, ← h.sq, hmm2, LinearMap.zero_apply, sub_eq_zero, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun γ _ => ?_
    rw [← (mq Γ l _).map_smul, smul_comm]
    change _ = o γ • (ψb i _).val • mm x i
    rw [hψb, π.map_smul, c.map_smul]⟩
  have Ji : Function.Injective J := fun x y e => Subtype.ext (LinearMap.ext fun b => by
    obtain ⟨u, f, rfl⟩ := h.onto b
    have e1 : t x = t y := congrArg (fun z => z.1.1) e
    have e2 : mm x = mm y := funext fun i => congrArg (fun z => (z.1.2 i : M)) e
    have e3 : x.1 (φ₀ f) = y.1 (φ₀ f) := (ht x f).symm.trans (e1 ▸ ht y f)
    rw [map_sub, map_sub, hmm2, hmm2, e2, e3])
  have c2 : Sel.ncard ≤ Nat.card Θ.ker := Nat.card_le_card_of_injective J Ji
  refine ⟨Set.finite_coe_iff.1 (Finite.of_injective J Ji), ?_⟩
  let β := (B0.comp Θ.range.subtype).flip
  have c3 := perp (U := Θ.range) (fun u => Subtype.ext (by ext; simp [hM])) β
  have hβ : ∀ z : β.ker, ∀ x, B0 (Θ x) z = 0 := fun z x => DFunLike.congr_fun z.2 ⟨_, x, rfl⟩
  have z0 : ∀ i, Nr Γ (rk hM (ψb i) 0) = 0 := fun i => LinearMap.ext fun x => by
    simp [Nr_apply, rk]
  have b1 : ∀ z : β.ker, ∀ x, qm l (φ ∘ₗ π) (z.1 x) = 0 := fun z => LinearMap.congr_fun
    (hBF.higmanPairing_nondegenerate_right hT' hM Q_kill (qm l (φ ∘ₗ π) ∘ₗ z.1) fun η => by
      rw [← hB0.adj hBF, ← hβ z (η, 0), hΘ]; simp [z0])
  have b2 : ∀ z : β.ker, ∀ i, ∀ x ∈ L i, ψb i (z.1 x) = 0 := fun z i x hx => by
    have := hβ z (0, Pi.single i ⟨x, hx⟩)
    rw [hΘ, Finset.sum_eq_single i (fun j _ hj => by simp [hj, z0]) (by simp)] at this
    simpa [hB0.one hT' hM] using this
  let ρ := (QuotientAddGroup.mk' (post M (q1 l π)).range).comp β.ker.subtype
  have c4 := card_eq_card_ker_mul_card_range₂ ρ
  have c5 : Nat.card ρ.ker ≤ Nat.card (post M (q1 l π)).range := Nat.card_le_card_of_injective
    (fun z => ⟨z.1.1, (QuotientAddGroup.eq_zero_iff _).1 z.2⟩)
    fun a b e => Subtype.ext (Subtype.ext (Subtype.mk.inj e))
  have c6 := card_eq_card_ker_mul_card_range₂ (post M (q1 l π))
  choose zz hzz using fun x : ρ.range => x.2
  choose Φ hΦ using fun x : ρ.range => rel_ex hT h hM hε hκe hdiv (b1 (zz x))
  choose μ hμ using fun x : (cob M Ω p).range => x.2
  let K : ρ.range × (cob M Ω p).range → H → M →+ Ω := fun x => Φ x.1 + x.2
  have hK : ∀ x, Rel d ι φ₀ c φ π p κ ε (zz x.1).1 (K x) := fun x => by
    have := (hΦ x.1).cob (μ x.2)
    rwa [hμ] at this
  have Ki : Function.Injective K := fun x y e => by
    have r := (hK x).sub (hK y)
    rw [e, sub_self] at r
    have e1 : x.1 = y.1 := Subtype.ext (by
      rw [← hzz, ← hzz, ← sub_eq_zero, ← map_sub]
      exact (QuotientAddGroup.eq_zero_iff _).2 (r.zero hT h hM hε hp hκ hκe hfix))
    refine Prod.ext e1 (Subtype.ext ?_)
    simpa [K, e1] using e
  have := Fintype.ofFinite (ρ.range × (cob M Ω p).range)
  refine ⟨Finset.univ.image K, fun Ψ hΨ => ?_, ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hΨ
    obtain ⟨k1, k2, k3⟩ := (hK x).mem hl hM hε
    refine ⟨k1, k2, fun y => ?_⟩
    obtain ⟨α, a, q, w, e1, e2, e3, e4⟩ := k3 y
    exact ⟨α, a, c (π q), w, e1, e2, e3, fun i hi => by rw [← hψb, e4, b2 _ i y hi]⟩
  · rw [Finset.card_image_of_injective _ Ki, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_prod]
    rw [← card_flip hM P1_kill h.hig, kq] at c6
    rw [← card_flip hM Q_kill (satisfiesHigman_quotient_ell (l := l) (satisfiesHigman_fin_pi_groupRing (Γ := Γ) n)), c4] at c3
    exact arith c1 c2 c3 c5 c6 hc cB Nat.card_pos Nat.card_pos
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
variable {Γ H : Type} [Group Γ] [Group H]

section
variable {J I : Type} [AddCommGroup J] [Module (IntegralGroupRing₂ Γ) J] (p : H →* Γ) (D : I → Subgroup H) (ρ : I → H → J)
def SpR : Submodule (IntegralGroupRing₂ Γ) (J × ((Σ i, D i) →₀ IntegralGroupRing₂ Γ)) := Submodule.span _
  ({x | ∃ (i : I) (g h : D i), x = (0, Finsupp.single ⟨i, g * h⟩ 1 - Finsupp.single ⟨i, g⟩ 1 -
      Finsupp.single ⟨i, h⟩ (o (p g)))} ∪
    {x | ∃ (i : I) (n : D i), p n = 1 ∧ x = (ρ i n, -Finsupp.single ⟨i, n⟩ 1)})
abbrev Sp : Type := (J × ((Σ i, D i) →₀ IntegralGroupRing₂ Γ)) ⧸ SpR p D ρ
def inJ : J →ₗ[IntegralGroupRing₂ Γ] Sp p D ρ := (SpR p D ρ).mkQ ∘ₗ LinearMap.inl _ _ _
def dd (i : I) (g : D i) : Sp p D ρ := (SpR p D ρ).mkQ (0, Finsupp.single ⟨i, g⟩ 1)
def SpU (U : Submodule (IntegralGroupRing₂ Γ) J) : Submodule (IntegralGroupRing₂ Γ) (Sp p D ρ) := (U.prod ⊤).map (SpR p D ρ).mkQ
end

section
variable {X R : Type} [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] (p : H →* Γ) (r : H → X) (c : R → H) (T : Type)
abbrev SpG : Type := Sp p (fun _ : Unit => ⊤) fun _ => r
def dG (g : H) : SpG p r := dd p (fun _ : Unit => ⊤) (fun _ => r) () ⟨g, trivial⟩
def FramingRelationSubmodule : Submodule (IntegralGroupRing₂ Γ) (SpG p r × (T ⊕ R → IntegralGroupRing₂ Γ)) := Submodule.span _
  {x | ∃ j, x = (dG p r (c j), -Pi.single (Sum.inr j) (o (p (c j)) - 1))}
abbrev BB : Type := (SpG p r × (T ⊕ R → IntegralGroupRing₂ Γ)) ⧸ FramingRelationSubmodule p r c T
def bX : X →ₗ[IntegralGroupRing₂ Γ] BB p r c T := (FramingRelationSubmodule p r c T).mkQ ∘ₗ LinearMap.inl _ _ _ ∘ₗ inJ p _ _
def bd (g : H) : BB p r c T := (FramingRelationSubmodule p r c T).mkQ (dG p r g, 0)
def bb (s : T ⊕ R) : BB p r c T := (FramingRelationSubmodule p r c T).mkQ (0, Pi.single s 1)
end

def Eqv {J : Type} [AddCommGroup J] [Module (IntegralGroupRing₂ Γ) J] (p : H →* Γ) (D : Subgroup H) (r : H → J) : Prop :=
  (∀ n ∈ D, ∀ n' ∈ D, p n = 1 → p n' = 1 → r (n * n') = r n + r n') ∧
  ∀ g ∈ D, ∀ n ∈ D, p n = 1 → r (g * n * g⁻¹) = o (p g) • r n
def IsTransferImage [Fintype Γ] {J : Type} [AddCommGroup J] (p : H →* Γ) (r : H → J) (S : Subgroup H) (g : H)
    (x : J) : Prop := ∃ t : Γ → H, (∀ γ ∈ S.map p, t γ ∈ S ∧ p (t γ) = γ) ∧
  x = ∑ γ ∈ Finset.univ.filter (· ∈ S.map p), r (t γ * g * (t (γ * p g))⁻¹)
def CommutatorSet₃ (S : Subgroup H) : Set H := {x | ∃ a ∈ S, ∃ b ∈ S, x = a * b * a⁻¹ * b⁻¹}
abbrev PermutationModule₂ (S : Subgroup Γ) : Type := IntegralGroupRing₂ Γ ⧸ Submodule.span (IntegralGroupRing₂ Γ) {x : IntegralGroupRing₂ Γ | ∃ γ ∈ S, x = o γ - 1}

structure Form (l : ℕ) [Fintype Γ] (p : H →* Γ) {X J Kx Y T R : Type} [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X]
    [AddCommGroup J] [Module (IntegralGroupRing₂ Γ) J] [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx] [MulAction Γ Y] [Fintype T]
    [Fintype R] (r : H → X) (Φ : J →ₗ[IntegralGroupRing₂ Γ] X) (κ : Kx →ₗ[IntegralGroupRing₂ Γ] J) (pr : Y → J →+ J)
    (U : Submodule (IntegralGroupRing₂ Γ) J) (D : T → Subgroup H) (y : T → Y) (ρ : T → H → J) (c : R → H) : Prop where
  prime : l.Prime
  surj : Function.Surjective p
  eqv : Eqv p ⊤ r
  r_surj : ∀ x, ∃ n, p n = 1 ∧ r n = x
  Φ_surj : Function.Surjective Φ
  projectionSmul₂ : ∀ (g : Γ) w a, o g • pr w a = pr (g • w) (o g • a)
  pr_idem : ∀ w a, pr w (pr w a) = pr w a
  projectionOrthogonal₂ : ∀ w w' a, w ≠ w' → pr w (pr w' a) = 0
  sep : ∀ a, (∀ w, pr w a = 0) → a = 0
  projection_on_subgroup : ∀ w, ∀ a ∈ U, pr w a ∈ U
  glue : ∀ f : Y → J, (∀ w, pr w (f w) = f w ∧ f w ∈ U) → ∃ a ∈ U, ∀ w, pr w a = f w
  full : ∀ i (γ : Γ) a, pr (γ • y i) a ∈ U
  y_inj : ∀ i i' (γ : Γ), γ • y i = y i' → i = i'
  stab : ∀ i, MulAction.stabilizer Γ (y i) = (D i).map p
  ρ_eqv : ∀ i, Eqv p (D i) (ρ i)
  ρ_range : ∀ i a, pr (y i) a = a ↔ ∃ n ∈ D i, p n = 1 ∧ ρ i n = a
  ρ_Φ : ∀ i, ∀ n ∈ D i, p n = 1 → Φ (ρ i n) = r n
  unr : ∀ w, (∀ i (γ : Γ), γ • y i ≠ w) → ∀ S ≤ MulAction.stabilizer Γ w,
    (∀ a ∈ U, pr w a = a → (∀ g ∈ S, o g • a = a) → ∃ b ∈ U, pr w b = b ∧ a = GroupRingNormElement₂ S • b) ∧
    ∀ a ∈ U, pr w a = a → GroupRingNormElement₂ S • a = 0 →
      a ∈ AddSubgroup.closure {x | ∃ g ∈ S, ∃ b ∈ U, pr w b = b ∧ x = o g • b - b}
  locS : ∀ i, ∀ S ≤ D i, D i ⊓ p.ker ≤ S → ∀ a, pr (y i) a = a → (∀ s ∈ S, o (p s) • a = a) →
    ∃ g ∈ S, IsTransferImage p (ρ i) S g a
  locI : ∀ i, ∀ S ≤ D i, D i ⊓ p.ker ≤ S → ∀ g ∈ S, IsTransferImage p (ρ i) S g 0 →
    g ∈ Subgroup.closure (CommutatorSet₃ S ∪ {n | n ∈ D i ∧ p n = 1 ∧ ρ i n = 0})
  globalRecSurjective : ∀ S : Subgroup H, p.ker ≤ S → IsPGroup l (S.map p) → ∀ x : X, (∀ s ∈ S, o (p s) • x = x) →
    ∃ g ∈ S, IsTransferImage p r S g x
  globalRecInjective : ∀ S : Subgroup H, p.ker ≤ S → IsPGroup l (S.map p) → ∀ g ∈ S, IsTransferImage p r S g 0 →
    g ∈ Subgroup.closure (CommutatorSet₃ S ∪ {n | p n = 1 ∧ r n = 0} ∪ {x | x ∈ S ∧ ∃ j h, x = h * c j * h⁻¹})
  c_sq : ∀ j, c j * c j = 1
  c_ne : ∀ j, p (c j) ≠ 1
  ind : ∀ j₀ h₀, ∃ χ : (Subgroup.zpowers (p (h₀ * c j₀ * h₀⁻¹))).comap p →* ℤˣ,
    (∀ n, p n.1 = 1 → r n.1 = 0 → χ n = 1) ∧ ∀ x j h, x.1 = h * c j * h⁻¹ →
      (χ x = 1 ↔ ¬ (j = j₀ ∧ (p h = p h₀ ∨ p h = p (h₀ * c j₀))))
  tfU : ∀ a, l • a ∈ U → a ∈ U
  fin : Finite (X ⧸ U.map Φ)
  inj : Function.Injective κ
  ker : ∀ a, Φ (κ a) = 0
  div : ∀ b, Φ b = 0 → ∃ a b', Φ b' = 0 ∧ b = κ a + l • b'
  tf : ∀ b a, Φ b = 0 → l • b = κ a → b ∈ LinearMap.range κ
  divE : ∀ b ∈ U, Φ b = 0 → ∃ a, ∃ b' ∈ U, Φ b' = 0 ∧ b = κ a + l • b'
  fgE : Module.Finite (IntegralGroupRing₂ Γ) (U.comap κ)
  euler : ∀ h, Add (Γ := Γ) h → h (ModuleCat.of _ (U.comap κ)) + h (ModuleCat.of _ (PermutationModule₂ (⊤ : Subgroup Γ))) =
    ∑ i, h (ModuleCat.of _ (PermutationModule₂ ((D i).map p))) + ∑ j, h (ModuleCat.of _ (PermutationModule₂ (Subgroup.zpowers (p (c j)))))

namespace T
def Build : Prop := ∀ (l : ℕ) (Γ H : Type) [Group Γ] [Group H] [Fintype Γ] (p : H →* Γ)
  (X J Kx Y T R : Type) [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup J] [Module (IntegralGroupRing₂ Γ) J]
  [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx] [MulAction Γ Y] [Fintype T] [Fintype R] (r : H → X)
  (Φ : J →ₗ[IntegralGroupRing₂ Γ] X) (κ : Kx →ₗ[IntegralGroupRing₂ Γ] J) (pr : Y → J →+ J) (U : Submodule (IntegralGroupRing₂ Γ) J)
  (D : T → Subgroup H) (y : T → Y) (ρ : T → H → J) (c : R → H), Form l p r Φ κ pr U D y ρ c →
  ∀ d : Sp p D ρ →ₗ[IntegralGroupRing₂ Γ] BB p r c T, (∀ a, d (inJ p D ρ a) = bX p r c T (Φ a)) →
    (∀ i g, d (dd p D ρ i g) = bd p r c T g - (o (p g) - 1) • bb p r c T (Sum.inl i)) →
    Tate l Γ (SpU p D ρ U) d (inJ p D ρ ∘ₗ κ)
def TransferComparison : Prop := ∀ (Γ H : Type) [Group Γ] [Group H] [Fintype Γ] (p : H →* Γ) (J A : Type)
  [AddCommGroup J] [CommGroup A] (r : H → J) (S : Subgroup H) (χ : Multiplicative J →* A)
  (χ' : p.ker.subgroupOf S →* A) [(p.ker.subgroupOf S).FiniteIndex],
  (∀ n, χ' n = χ (Multiplicative.ofAdd (r n.1.1))) → ∀ (g : S) x, IsTransferImage p r S g x →
  χ (Multiplicative.ofAdd x) = MonoidHom.transfer χ' g
def Closed : Prop := ∀ (S : Type) [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [CompactSpace S]
  [T2Space S] (N : Subgroup S) [N.Normal], IsOpen (N : Set S) →
  (commutator S).topologicalClosure ≤ commutator S ⊔ ⁅N, N⁆.topologicalClosure
end T
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace TransferComparison
variable {Γ H : Type} [Group Γ] [Group H] (p : H →* Γ) (S : Subgroup H)

def pq : S ⧸ p.ker.subgroupOf S → Γ := fun q => Quotient.liftOn' q (fun s : S => p s) (by
  intro a b h
  have h1 := QuotientGroup.leftRel_apply.mp h
  have h2 : p ((a : H)⁻¹ * b) = 1 := by
    simpa [Subgroup.mem_subgroupOf, MonoidHom.mem_ker] using h1
  rw [map_mul, map_inv, inv_mul_eq_one] at h2
  exact h2)

theorem quotientKerMap_mk (s : S) : pq p S (s : S ⧸ p.ker.subgroupOf S) = p s := rfl

theorem pq_injective : Function.Injective (pq p S) := by
  intro q q' h
  induction q using QuotientGroup.induction_on with | _ a =>
  induction q' using QuotientGroup.induction_on with | _ b =>
  rw [quotientKerMap_mk, quotientKerMap_mk] at h
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
  simp [h]

theorem quotientKerMap_smul (g : S) (q : S ⧸ p.ker.subgroupOf S) : pq p S (g • q) = p g * pq p S q := by
  induction q using QuotientGroup.induction_on with | _ a =>
  show pq p S ((g * a : S) : S ⧸ p.ker.subgroupOf S) = _
  rw [quotientKerMap_mk, quotientKerMap_mk]; simp

theorem pq_mem_map (q : S ⧸ p.ker.subgroupOf S) : pq p S q ∈ S.map p := by
  induction q using QuotientGroup.induction_on with | _ a =>
  exact ⟨a, a.2, rfl⟩

end TransferComparison

open TransferComparison in
theorem verLem : T.TransferComparison := by
  intro Γ H _ _ _ p J A _ _ r S χ χ' _ hχ g x hv
  obtain ⟨t, ht, hx⟩ := hv
  have hm : ∀ q, (pq p S q)⁻¹ ∈ S.map p := fun q => inv_mem (pq_mem_map p S q)
  let f : S ⧸ p.ker.subgroupOf S → S := fun q => ⟨(t (pq p S q)⁻¹)⁻¹, inv_mem (ht _ (hm q)).1⟩
  have hf : ∀ q, ((f q : S) : S ⧸ p.ker.subgroupOf S) = q := fun q => by
    apply pq_injective p S
    rw [quotientKerMap_mk]
    simp [f, (ht _ (hm q)).2]
  let Tr : (p.ker.subgroupOf S).LeftTransversal := ⟨Set.range f, Subgroup.isComplement_range_left hf⟩
  have key : ∀ q, (Tr.2.leftQuotientEquiv q : S) = f q :=
    fun q => Subgroup.IsComplement.leftQuotientEquiv_apply hf q
  rw [MonoidHom.transfer_def χ' Tr g]
  let := (p.ker.subgroupOf S).fintypeQuotientOfFiniteIndex
  show _ = ∏ q, _
  rw [hx, ofAdd_sum, map_prod]
  symm
  refine Finset.prod_nbij (fun q => (pq p S q)⁻¹) ?_ ?_ ?_ ?_
  · intro q _
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm q⟩)
  · intro q _ q' _ h
    exact pq_injective p S (inv_injective h)
  · intro γ hγ
    have hγ' : γ ∈ S.map p := by simpa using hγ
    obtain ⟨s, hs, rfl⟩ := hγ'
    refine ⟨((⟨s, hs⟩⁻¹ : S) : S ⧸ p.ker.subgroupOf S), by simp, ?_⟩
    show (pq p S _)⁻¹ = _
    rw [quotientKerMap_mk]; simp
  · intro q _
    rw [hχ]
    congr 3
    simp only [Subgroup.smul_apply_eq_smul_apply_inv_smul, key, f, quotientKerMap_smul]
    simp [mul_assoc]
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical commutatorElement
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace Closed
variable {G : Type} [Group G]

theorem comap_comm (M : Subgroup G) [M.Normal] :
    (commutator (G ⧸ M)).comap (QuotientGroup.mk' M) = commutator G ⊔ M := by
  have h : commutator (G ⧸ M) = (commutator G).map (QuotientGroup.mk' M) := by
    rw [commutator_def, commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)]
  rw [h, Subgroup.comap_map_eq, QuotientGroup.ker_mk']

def cm (A : Subgroup G) [hN : A.Normal] (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (s : G) : A →* G where
  toFun n := s * n * s⁻¹ * (n : G)⁻¹
  map_one' := by simp
  map_mul' a b := by
    have h1 : s * b * s⁻¹ ∈ A := hN.conj_mem _ b.2 s
    have h3 := hA _ h1 _ (inv_mem a.2)
    have h2 : (b : G)⁻¹ * (a : G)⁻¹ = (a : G)⁻¹ * (b : G)⁻¹ := hA _ (inv_mem b.2) _ (inv_mem a.2)
    simp only [Subgroup.coe_mul, mul_inv_rev]
    calc s * (a * b) * s⁻¹ * ((b : G)⁻¹ * (a : G)⁻¹)
        = s * a * s⁻¹ * (((s * b * s⁻¹) * (a : G)⁻¹) * (b : G)⁻¹) := by rw [h2]; group
      _ = _ := by rw [h3]; group

theorem cm_apply (A : Subgroup G) [A.Normal] (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (s : G) (n : A) :
    cm A hA s n = ⁅s, (n : G)⁆ := rfl

theorem compact_sup {A H K : Subgroup G} [TopologicalSpace G] [IsTopologicalGroup G]
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hH : H ≤ A) (hK : K ≤ A)
    (cH : IsCompact (H : Set G)) (cK : IsCompact (K : Set G)) :
    IsCompact ((H ⊔ K : Subgroup G) : Set G) := by
  have c : ∀ h ∈ A, ∀ k ∈ A, h * k * h⁻¹ = k := fun h hh k hk => by
    rw [hA h hh k hk, mul_inv_cancel_right]
  have hn : H ≤ Subgroup.normalizer K := by
    intro h hh
    rw [Subgroup.mem_normalizer_iff]
    intro k
    constructor
    · intro hk
      rwa [c h (hH hh) k (hK hk)]
    · intro hk
      have := c h⁻¹ (inv_mem (hH hh)) _ (hK hk)
      simp only [inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] at this
      rw [this]; simpa [mul_assoc] using hk
  rw [Subgroup.coe_mul_of_left_le_normalizer_right H K hn]
  exact cH.mul cK

theorem compact_finset {ι : Type} {A : Subgroup G} [TopologicalSpace G] [IsTopologicalGroup G]
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (K : ι → Subgroup G) (hK : ∀ i, K i ≤ A)
    (cK : ∀ i, IsCompact (K i : Set G)) (F : Finset ι) :
    IsCompact ((F.sup K : Subgroup G) : Set G) ∧ F.sup K ≤ A := by
  induction F using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert i F _ ih =>
    rw [Finset.sup_insert]
    exact ⟨compact_sup hA (hK i) ih.2 (cK i) ih.1, sup_le (hK i) ih.2⟩

theorem comm_central {R : Type} [Group R] (u v α β : R) (hα : ∀ z, α * z = z * α)
    (hβ : ∀ z, β * z = z * β) : ⁅u * α, v * β⁆ = ⁅u, v⁆ := by
  have e1 : u * α * (v * β) = u * v * (α * β) := by
    simp only [mul_assoc]; rw [← mul_assoc α v, hα v, mul_assoc]
  have e2 : v * β * (u * α) = v * u * (α * β) := by
    simp only [mul_assoc]; rw [← mul_assoc β u, hβ u, mul_assoc, hβ α]
  have e3 : ∀ x y : R, ⁅x, y⁆ = (x * y) * (y * x)⁻¹ := fun x y => by
    simp [commutatorElement_def, mul_assoc]
  rw [e3, e3, e1, e2]
  simp [mul_assoc]

theorem fin_comm (A B : Subgroup G) [B.Normal] [Finite (G ⧸ A)] (hB : ⁅(⊤ : Subgroup G), A⁆ ≤ B) :
    Finite (commutator (G ⧸ B)) := by
  have central : ∀ a ∈ A, ∀ z : G ⧸ B, (a : G ⧸ B) * z = z * (a : G ⧸ B) := by
    intro a ha z
    induction z using QuotientGroup.induction_on with | _ x =>
    have h1 : ⁅x, a⁆ ∈ B := hB (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) ha)
    have h2 : QuotientGroup.mk' B ⁅x, a⁆ = 1 := (QuotientGroup.eq_one_iff _).2 h1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h2
    exact h2.symm
  have hs : (commutatorSet (G ⧸ B)).Finite := by
    refine (Set.finite_range fun q : (G ⧸ A) × (G ⧸ A) =>
      ⁅((q.1.out : G) : G ⧸ B), ((q.2.out : G) : G ⧸ B)⁆).subset ?_
    rintro _ ⟨x, y, rfl⟩
    induction x using QuotientGroup.induction_on with | _ x =>
    induction y using QuotientGroup.induction_on with | _ y =>
    have key : ∀ z : G, (z : G ⧸ A).out⁻¹ * z ∈ A := fun z =>
      QuotientGroup.eq.1 (QuotientGroup.out_eq' (z : G ⧸ A))
    refine ⟨((x : G ⧸ A), (y : G ⧸ A)), ?_⟩
    have hx : (x : G ⧸ B) = (((x : G ⧸ A).out : G) : G ⧸ B) * (((x : G ⧸ A).out⁻¹ * x : G) : G ⧸ B) := by
      rw [← QuotientGroup.mk_mul, mul_inv_cancel_left]
    have hy : (y : G ⧸ B) = (((y : G ⧸ A).out : G) : G ⧸ B) * (((y : G ⧸ A).out⁻¹ * y : G) : G ⧸ B) := by
      rw [← QuotientGroup.mk_mul, mul_inv_cancel_left]
    show _ = ⁅(x : G ⧸ B), (y : G ⧸ B)⁆
    rw [hx, hy, comm_central _ _ _ _ (central _ (key x)) (central _ (key y))]
  have : Finite (commutatorSet (G ⧸ B)) := hs
  infer_instance

theorem closed_comm [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (A : Subgroup G) [A.Normal] (ho : IsOpen (A : Set G)) (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) :
    IsClosed (commutator G : Set G) := by
  have hfin : Finite (G ⧸ A) := A.quotient_finite_of_isOpen ho
  have := Fintype.ofFinite (G ⧸ A)
  have hcA : IsCompact (A : Set G) := (A.isClosed_of_isOpen ho).isCompact
  have : CompactSpace A := isCompact_iff_compactSpace.1 hcA
  let K : G ⧸ A → Subgroup G := fun q => (cm A hA q.out).range
  have cK : ∀ q, IsCompact (K q : Set G) := fun q => by
    show IsCompact ((cm A hA q.out).range : Set G)
    rw [MonoidHom.coe_range]
    apply isCompact_range
    show Continuous fun n : A => q.out * (n : G) * q.out⁻¹ * (n : G)⁻¹
    fun_prop
  have hK : ∀ q, K q ≤ A := by
    rintro q _ ⟨n, rfl⟩
    rw [cm_apply]
    exact Subgroup.commutator_le_right (⊤ : Subgroup G) A
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) n.2)
  have hBK : ⁅(⊤ : Subgroup G), A⁆ = Finset.univ.sup K := by
    apply le_antisymm
    · rw [Subgroup.commutator_le]
      intro s _ n hn
      have hs : (s : G ⧸ A).out⁻¹ * s ∈ A := QuotientGroup.eq.1 (QuotientGroup.out_eq' (s : G ⧸ A))
      refine (Finset.le_sup (f := K) (Finset.mem_univ (s : G ⧸ A))) ⟨⟨n, hn⟩, ?_⟩
      rw [cm_apply]
      obtain ⟨a, ha, e⟩ : ∃ a ∈ A, s = (s : G ⧸ A).out * a := ⟨_, hs, by simp⟩
      generalize (s : G ⧸ A).out = w at e
      have h1 := hA a ha n hn
      simp only [commutatorElement_def]
      rw [e]
      calc w * n * w⁻¹ * n⁻¹ = w * (n * a) * a⁻¹ * w⁻¹ * n⁻¹ := by group
        _ = _ := by rw [← h1]; group
    · refine Finset.sup_le fun q _ => ?_
      rintro _ ⟨n, rfl⟩
      rw [cm_apply]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) n.2
  have cB : IsClosed ((⁅(⊤ : Subgroup G), A⁆ : Subgroup G) : Set G) := by
    rw [hBK]
    exact (compact_finset hA K hK cK _).1.isClosed
  have hfc : Finite (commutator (G ⧸ (⁅(⊤ : Subgroup G), A⁆ : Subgroup G))) :=
    fin_comm A _ le_rfl
  have hc : IsClosed (commutator (G ⧸ (⁅(⊤ : Subgroup G), A⁆ : Subgroup G)) :
      Set (G ⧸ (⁅(⊤ : Subgroup G), A⁆ : Subgroup G))) := by
    have : T1Space (G ⧸ (⁅(⊤ : Subgroup G), A⁆ : Subgroup G)) :=
      QuotientGroup.t1Space_iff.2 cB
    exact (Set.toFinite _).isClosed
  have h2 := hc.preimage (QuotientGroup.continuous_mk (N := (⁅(⊤ : Subgroup G), A⁆ : Subgroup G)))
  have h3 : (commutator G ⊔ ⁅(⊤ : Subgroup G), A⁆ : Subgroup G) = commutator G :=
    sup_eq_left.2 (by rw [commutator_def]; exact Subgroup.commutator_mono le_rfl le_top)
  rw [← h3, ← comap_comm]
  exact h2
end Closed

open Closed in
theorem closed : T.Closed := by
  intro S _ _ _ _ _ N _ ho
  let M := (⁅N, N⁆ : Subgroup S).topologicalClosure
  have hMn : M.Normal := Subgroup.is_normal_topologicalClosure _
  have hMc : IsClosed (M : Set S) := Subgroup.isClosed_topologicalClosure _
  let A : Subgroup (S ⧸ M) := N.map (QuotientGroup.mk' M)
  have hAn : A.Normal := Subgroup.Normal.map ‹_› _ (QuotientGroup.mk'_surjective M)
  have hoA : IsOpen (A : Set (S ⧸ M)) := by
    rw [Subgroup.coe_map]
    exact QuotientGroup.isOpenMap_coe _ ho
  have hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have h1 : ⁅a, b⁆ ∈ M := Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator ha hb)
    have h2 : QuotientGroup.mk' M ⁅a, b⁆ = 1 := (QuotientGroup.eq_one_iff _).2 h1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h2
    exact h2
  have cl := closed_comm A hoA hA
  have h3 := cl.preimage (QuotientGroup.continuous_mk (N := M))
  have h4 : IsClosed (((commutator (S ⧸ M)).comap (QuotientGroup.mk' M) : Subgroup S) : Set S) := h3
  rw [comap_comm] at h4
  exact Subgroup.topologicalClosure_minimal _ le_sup_left h4
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace ContinuousAuxiliaryCharacter
variable {Γ : Type} [Group Γ]

theorem permutationModule_mk_eq_of_inv_mul_mem {S : Subgroup Γ} {g g' : Γ} (h : g⁻¹ * g' ∈ S) :
    (Submodule.Quotient.mk (o g') : PermutationModule₂ S) = Submodule.Quotient.mk (o g) := by
  rw [Submodule.Quotient.eq]
  have : o g' - o g = o g • (o (g⁻¹ * g') - 1) := by
    rw [smul_eq_mul, mul_sub, ← map_mul, mul_inv_cancel_left, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h, rfl⟩)

section perm
variable {Y I : Type} [MulAction Γ Y] (y : I → Y)

def permModuleToFun (i : I) : PermutationModule₂ (MulAction.stabilizer Γ (y i)) →ₗ[IntegralGroupRing₂ Γ] Fn (Γ := Γ) Y :=
  Submodule.liftQ _ (LinearMap.toSpanSingleton (IntegralGroupRing₂ Γ) _ (dl (y i))) (Submodule.span_le.2 (by
    rintro _ ⟨g, hg, rfl⟩
    show (LinearMap.toSpanSingleton (IntegralGroupRing₂ Γ) _ (dl (y i))) (o g - 1) = 0
    rw [LinearMap.toSpanSingleton_apply, sub_smul, one_smul, of_smul_delta,
      MulAction.mem_stabilizer_iff.1 hg, sub_self]))

theorem permModuleToFun_mk (i : I) (x : IntegralGroupRing₂ Γ) : permModuleToFun y i (Submodule.Quotient.mk x) = x • dl (y i) := rfl

variable [Fintype I]
def Ψ : (∀ i, PermutationModule₂ (MulAction.stabilizer Γ (y i))) →ₗ[IntegralGroupRing₂ Γ] Fn (Γ := Γ) Y :=
  ∑ i, (permModuleToFun y i).comp (LinearMap.proj i)

theorem Ψ_single (i : I) (z : PermutationModule₂ (MulAction.stabilizer Γ (y i))) : Ψ (Γ := Γ) y (Pi.single i z) = permModuleToFun y i z := by
  rw [Ψ, LinearMap.sum_apply, Finset.sum_eq_single i (fun j _ hj => by
    rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hj, map_zero])
    (fun h => absurd (Finset.mem_univ i) h), LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same]

theorem Ψ_surj (htr : ∀ u, ∃ i, ∃ γ : Γ, γ • y i = u) [Fintype Y] : Function.Surjective (Ψ (Γ := Γ) y) := by
  have hd : ∀ u, dl u ∈ LinearMap.range (Ψ (Γ := Γ) y) := fun u => by
    obtain ⟨i, γ, rfl⟩ := htr u
    exact ⟨Pi.single i (Submodule.Quotient.mk (o γ)), by rw [Ψ_single, permModuleToFun_mk, of_smul_delta]⟩
  intro f
  rw [fn_eq f]
  exact LinearMap.mem_range.1 (Submodule.sum_mem _ fun u _ => zsmul_mem (hd u) _)

theorem single_zsmul {M : I → Type} [∀ i, AddCommGroup (M i)] (i : I) (n : ℤ) (z : M i) :
    Pi.single i (n • z) = n • Pi.single i z := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem Ψ_inj (hinj : ∀ i i' (γ : Γ), γ • y i = y i' → i = i') (htr : ∀ u, ∃ i, ∃ γ : Γ, γ • y i = u)
    [Fintype Y] : Function.Injective (Ψ (Γ := Γ) y) := by
  choose iOf γOf hγ using htr
  let Ξ : Fn (Γ := Γ) Y →+ ∀ i, PermutationModule₂ (MulAction.stabilizer Γ (y i)) := AddMonoidHom.mk'
    (fun f => ∑ u, f.val u • Pi.single (iOf u) (Submodule.Quotient.mk (o (γOf u))))
    fun a b => by simp only [GroupRingModuleOfRep.val_add, Pi.add_apply, add_zsmul, Finset.sum_add_distrib]
  have hΞ : ∀ u, Ξ (dl u) = Pi.single (iOf u) (Submodule.Quotient.mk (o (γOf u))) := fun u => by
    change ∑ v, (dl u).val v • _ = _
    rw [Finset.sum_eq_single u (fun v _ hv => by rw [delta_val₃, if_neg hv, zero_zsmul])
      (fun h => absurd (Finset.mem_univ u) h), delta_val₃, if_pos rfl, one_zsmul]
  have key : ∀ (i j : I) (g γ' : Γ), γ' • y j = g • y i →
      (Pi.single j (Submodule.Quotient.mk (o γ')) : ∀ i, PermutationModule₂ (MulAction.stabilizer Γ (y i))) =
        Pi.single i (Submodule.Quotient.mk (o g)) := by
    intro i j g γ' h
    obtain rfl := hinj j i (g⁻¹ * γ') (by rw [mul_smul, h, inv_smul_smul])
    congr 1
    exact permutationModule_mk_eq_of_inv_mul_mem (MulAction.mem_stabilizer_iff.2 (by rw [mul_smul, h, inv_smul_smul]))
  have hs : ∀ i (a : IntegralGroupRing₂ Γ), Ξ (Ψ (Γ := Γ) y (Pi.single i (Submodule.Quotient.mk a))) =
      Pi.single i (Submodule.Quotient.mk a) := by
    intro i a
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      rw [Ψ_single, permModuleToFun_mk]
      change Ξ (o g • dl (y i)) = _
      rw [of_smul_delta, hΞ]
      exact key i _ g _ (hγ _)
    | add a b ha hb =>
      rw [Submodule.Quotient.mk_add, Pi.single_add, map_add, map_add, ha, hb]
    | smul n a ha =>
      rw [Submodule.Quotient.mk_smul, single_zsmul, map_zsmul, map_zsmul, ha]
  have hx : ∀ x, Ξ (Ψ (Γ := Γ) y x) = x := fun x => by
    rw [← Finset.univ_sum_single x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (x i)
    rw [← ha]
    exact hs i a
  intro a b e
  rw [← hx a, e, hx b]

theorem Ψ_bij (hinj : ∀ i i' (γ : Γ), γ • y i = y i' → i = i') (htr : ∀ u, ∃ i, ∃ γ : Γ, γ • y i = u)
    [Fintype Y] : Function.Bijective (Ψ (Γ := Γ) y) := ⟨Ψ_inj y hinj htr, Ψ_surj y htr⟩
end perm

theorem top_bij : Function.Bijective fun n : ℤ => n • (Submodule.Quotient.mk 1 : PermutationModule₂ (⊤ : Subgroup Γ)) := by
  refine ⟨fun a b e => ?_, fun x => ?_⟩
  · let ε : IntegralGroupRing₂ Γ →+* ℤ := (MonoidAlgebra.lift ℤ ℤ Γ 1).toRingHom
    have hε : ∀ x ∈ Submodule.span (IntegralGroupRing₂ Γ) {x : IntegralGroupRing₂ Γ | ∃ γ ∈ (⊤ : Subgroup Γ), x = o γ - 1}, ε x = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨γ, -, rfl⟩ := hx
        simp [ε, o]
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul r x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]
    have e' : (Submodule.span (IntegralGroupRing₂ Γ) {x : IntegralGroupRing₂ Γ | ∃ γ ∈ (⊤ : Subgroup Γ), x = o γ - 1}).mkQ (a • (1 : IntegralGroupRing₂ Γ)) =
        (Submodule.span (IntegralGroupRing₂ Γ) {x : IntegralGroupRing₂ Γ | ∃ γ ∈ (⊤ : Subgroup Γ), x = o γ - 1}).mkQ (b • (1 : IntegralGroupRing₂ Γ)) := by
      rw [map_zsmul, map_zsmul]; exact e
    have := hε _ ((Submodule.Quotient.eq _).1 e')
    simpa [ε, sub_eq_zero] using this
  · obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      refine ⟨1, ?_⟩
      dsimp only
      rw [one_smul, Submodule.mkQ_apply, show (1 : IntegralGroupRing₂ Γ) = o 1 from (map_one o).symm]
      exact (permutationModule_mk_eq_of_inv_mul_mem (Subgroup.mem_top _)).symm
    | add a b ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨n, hn⟩ := hb
      exact ⟨m + n, by dsimp only at hm hn ⊢; rw [add_smul, hm, hn, map_add]⟩
    | smul n a ha =>
      obtain ⟨m, hm⟩ := ha
      exact ⟨n * m, by dsimp only at hm ⊢; rw [mul_smul, hm, map_zsmul]⟩

end ContinuousAuxiliaryCharacter
end PolarisedDeformation.GreenbergWilesCohomology
end
end
