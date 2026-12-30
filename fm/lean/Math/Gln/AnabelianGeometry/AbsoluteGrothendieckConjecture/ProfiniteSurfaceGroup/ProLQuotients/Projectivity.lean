import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.PermutationCocycles

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

section
variable {F : Type} [Group F] (U : Subgroup F)

open Classical in
def gr_sec (x : F ⧸ U) : F := if x = ((1 : F) : F ⧸ U) then 1 else x.out

theorem gr_sec_mk (x : F ⧸ U) : ((gr_sec U x : F) : F ⧸ U) = x := by
  unfold gr_sec; split_ifs with h
  · exact h.symm
  · exact QuotientGroup.out_eq' x

theorem gr_sec_one : gr_sec U ((1 : F) : F ⧸ U) = 1 := by unfold gr_sec; simp

theorem gr_mem (f : F) (a : F ⧸ U) : (gr_sec U a)⁻¹ * f * gr_sec U (f⁻¹ • a) ∈ U := by
  rw [mul_assoc, ← QuotientGroup.eq, gr_sec_mk]
  have : ((f * gr_sec U (f⁻¹ • a) : F) : F ⧸ U) = f • ((gr_sec U (f⁻¹ • a) : F) : F ⧸ U) := rfl
  rw [this, gr_sec_mk, smul_inv_smul]

theorem gr_fix (u : F) (hu : u ∈ U) : u • ((1 : F) : F ⧸ U) = ((1 : F) : F ⧸ U) := by
  show ((u * 1 : F) : F ⧸ U) = _
  rw [mul_one, QuotientGroup.eq, mul_one]; exact U.inv_mem hu

theorem gr_N_act (N : Subgroup F) (hNn : N.Normal) (hN : N ≤ U) (n : F) (hn : n ∈ N) (a : F ⧸ U) : n • a = a := by
  induction a using QuotientGroup.induction_on with
  | H g =>
    show ((n * g : F) : F ⧸ U) = g
    rw [QuotientGroup.eq]
    apply hN
    have := hNn.conj_mem _ (N.inv_mem hn) g⁻¹
    simpa [mul_assoc] using this

theorem gr_sec_inv (a : F ⧸ U) : (gr_sec U a)⁻¹ • a = ((1 : F) : F ⧸ U) := by
  have h := gr_sec_mk U a
  calc (gr_sec U a)⁻¹ • a = (gr_sec U a)⁻¹ • ((gr_sec U a : F) : F ⧸ U) := by rw [h]
    _ = (((gr_sec U a)⁻¹ * gr_sec U a : F) : F ⧸ U) := rfl
    _ = _ := by rw [inv_mul_cancel]

theorem gr_sec_tr (a b : F ⧸ U) : (gr_sec U a * (gr_sec U b)⁻¹)⁻¹ • a = b := by
  rw [mul_inv_rev, inv_inv, mul_smul, gr_sec_inv]
  show ((gr_sec U b * 1 : F) : F ⧸ U) = b
  rw [mul_one, gr_sec_mk]

variable {Q : Type} [Group Q]

def cosetCocycle (t : U →* Q) (f : F) (a : F ⧸ U) : Q := t ⟨_, gr_mem U f a⟩

theorem subgroup_hom_cocycle_mul (t : U →* Q) (f g : F) (a : F ⧸ U) :
    cosetCocycle U t (f * g) a = cosetCocycle U t f a * cosetCocycle U t g (f⁻¹ • a) := by
  unfold cosetCocycle
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  simp only [Subgroup.coe_mul, mul_inv_rev, mul_smul]
  group

theorem cosetCocycle_base_coset (t : U →* Q) (u : U) : cosetCocycle U t u ((1 : F) : F ⧸ U) = t u := by
  unfold cosetCocycle
  congr 1
  apply Subtype.ext
  simp only
  rw [gr_fix U _ (U.inv_mem u.2), gr_sec_one]
  simp
end

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [TotallyDisconnectedSpace F] (U : Subgroup F)

theorem gr_N_ex {Q : Type} [Group Q] (hU : IsOpen (U : Set F)) (t : U →* Q) (ht : IsLocallyConstant t) :
    ∃ N : Subgroup F, IsOpen (N : Set F) ∧ N.Normal ∧ N ≤ U ∧ ∀ n ∈ N, ∀ b : F ⧸ U, cosetCocycle U t n b = 1 := by
  have hK : IsOpen (((t.ker.map U.subtype : Subgroup F)) : Set F) := by
    rw [Subgroup.coe_map]
    refine hU.isOpenMap_subtype_val _ ?_
    have : ((t.ker : Subgroup U) : Set U) = t ⁻¹' {1} := by ext; simp
    rw [this]; exact ht.isOpen_fiber 1
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hK
    (Subgroup.one_mem _)
  have hNK : ∀ n ∈ (N : Subgroup F), n ∈ t.ker.map U.subtype := fun n hn => hN hn
  have hNU : (N : Subgroup F) ≤ U := fun n hn => by
    obtain ⟨u, -, rfl⟩ := Subgroup.mem_map.1 (hNK n hn); exact u.2
  refine ⟨N, N.isOpen, inferInstance, hNU, fun n hn b => ?_⟩
  unfold cosetCocycle
  have hm : (gr_sec U b)⁻¹ * n * gr_sec U b ∈ t.ker.map U.subtype := by
    apply hNK
    have := (inferInstance : (N : Subgroup F).Normal).conj_mem n hn (gr_sec U b)⁻¹
    simpa using this
  have e1 : n⁻¹ • b = b := gr_N_act U N inferInstance hNU n⁻¹ (N.inv_mem hn) b
  obtain ⟨u, hu, hue⟩ := Subgroup.mem_map.1 hm
  rw [MonoidHom.mem_ker] at hu
  have : (⟨_, gr_mem U n b⟩ : U) = u := Subtype.ext (by
    show (gr_sec U b)⁻¹ * n * gr_sec U (n⁻¹ • b) = (u : F)
    rw [e1]; exact hue.symm)
  rw [this]; exact hu

theorem isLocallyConstant_cosetCocycle {Q : Type} [Group Q] (hU : IsOpen (U : Set F)) (t : U →* Q) (ht : IsLocallyConstant t) :
    IsLocallyConstant (cosetCocycle U t) := by
  obtain ⟨N, hNo, -, -, h1⟩ := gr_N_ex U hU t ht
  refine gr_lc_inv _ N hNo fun f n hn => funext fun a => ?_
  rw [subgroup_hom_cocycle_mul, h1 n hn, mul_one]

theorem gr_rho_lc (hU : IsOpen (U : Set F)) : IsLocallyConstant (gr_rho : F → Equiv.Perm (F ⧸ U)) := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU U.one_mem
  refine gr_lc_inv _ N N.isOpen fun f n hn => ?_
  have : (gr_rho n : Equiv.Perm (F ⧸ U)) = 1 :=
    Equiv.ext fun a => gr_N_act U N inferInstance (fun x hx => hN hx) n hn a
  rw [map_mul, this, mul_one]

theorem gr_T_lc {Q : Type} [Group Q] (hU : IsOpen (U : Set F)) (t : U →* Q) (ht : IsLocallyConstant t) :
    IsLocallyConstant (gr_hom (cosetCocycle U t) (subgroup_hom_cocycle_mul U t)) :=
  ((isLocallyConstant_cosetCocycle U hU t ht).prodMk (gr_rho_lc U hU)).comp
    (fun p : ((F ⧸ U) → Q) × Equiv.Perm (F ⧸ U) => (⟨p.1, p.2⟩ : gr_W (F ⧸ U) Q))

theorem gr_proj {r : ℕ} (e : Fin (r + 1) → F) (he : FreeAll e) (hU : IsOpen (U : Set F))
    (P Q : Type) [Group P] [Group Q] [Finite P] [Finite Q] (π : P →* Q) (hπ : Function.Surjective π)
    (t : U →* Q) (ht : IsLocallyConstant t) :
    ∃ s : U →* P, IsLocallyConstant s ∧ ∀ u : U, π (s u) = t u := by
  have : Finite (F ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have := gr_W_finite (F ⧸ U) P
  have := gr_W_finite (F ⧸ U) Q
  set T := gr_hom (cosetCocycle U t) (subgroup_hom_cocycle_mul U t) with hT
  have hTl : IsLocallyConstant T := gr_T_lc U hU t ht
  let v : Fin (r + 1) → gr_W (F ⧸ U) P := fun i =>
    ⟨fun a => Function.surjInv hπ ((T (e i)).left a), (T (e i)).right⟩
  obtain ⟨S, ⟨hSl, hSe⟩, -⟩ := he (gr_W (F ⧸ U) P) v
  let Pm : gr_W (F ⧸ U) P →* gr_W (F ⧸ U) Q :=
    SemidirectProduct.map (π.compLeft (F ⧸ U)) (MonoidHom.id _) (fun g => by ext n a; rfl)
  have hPm : Pm.comp S = T := by
    obtain ⟨T0, -, hu⟩ := he (gr_W (F ⧸ U) Q) fun i => T (e i)
    have h1 := hu (Pm.comp S) ⟨by rw [MonoidHom.coe_comp]; exact hSl.comp _, fun i => by
      rw [MonoidHom.comp_apply, hSe i]
      refine SemidirectProduct.ext (funext fun a => ?_) rfl
      exact Function.surjInv_eq hπ _⟩
    have h2 := hu T ⟨hTl, fun i => rfl⟩
    rw [h1, h2]
  have hSr : ∀ f : F, (S f).right = gr_rho f := fun f => by
    have := congrArg (fun w : gr_W (F ⧸ U) Q => w.right) (DFunLike.congr_fun hPm f)
    exact this
  refine ⟨gr_res S hSr U ((1 : F) : F ⧸ U) (gr_fix U), ?_, fun u => ?_⟩
  · exact (hSl.comp_continuous continuous_subtype_val).comp (fun w : gr_W (F ⧸ U) P => w.left ((1 : F) : F ⧸ U))
  · rw [gr_res_apply]
    have := congrArg (fun w : gr_W (F ⧸ U) Q => w.left ((1 : F) : F ⧸ U)) (DFunLike.congr_fun hPm (u : F))
    simp only [MonoidHom.comp_apply] at this
    rw [← cosetCocycle_base_coset U t u]
    exact this

end

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
