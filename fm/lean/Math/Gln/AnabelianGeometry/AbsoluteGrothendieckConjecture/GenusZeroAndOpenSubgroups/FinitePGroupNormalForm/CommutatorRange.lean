import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements
namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.FinitePGroupNormalForm
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open scoped commutatorElement IsMulCommutative

theorem commutator_mul_mul_eq_of_mem_center {Q : Type} [Group Q] (a b w v : Q) (h1 : ⁅a, v⁆ ∈ Subgroup.center Q)
    (h2 : ⁅w, b⁆ ∈ Subgroup.center Q) (h3 : w * v = v * w) :
    (a * w) * (b * v) * (a * w)⁻¹ * (b * v)⁻¹ = ⁅w, b⁆ * ⁅a, v⁆ * (a * b * a⁻¹ * b⁻¹) := by
  have h4 : v * w⁻¹ = w⁻¹ * v := by
    have : w⁻¹ * (w * v) * w⁻¹ = w⁻¹ * (v * w) * w⁻¹ := by rw [h3]
    simpa [mul_assoc] using this
  have e1 : (a * w) * (b * v) * (a * w)⁻¹ * (b * v)⁻¹ =
      a * w * b * (v * w⁻¹) * a⁻¹ * v⁻¹ * b⁻¹ := by group
  have e2 : a * w * b * (w⁻¹ * v) * a⁻¹ * v⁻¹ * b⁻¹ = a * ⁅w, b⁆ * b * a⁻¹ * ⁅a, v⁆ * b⁻¹ := by
    simp only [commutatorElement_def]
    group
  rw [e1, h4, e2]
  rw [Subgroup.mem_center_iff] at h1 h2
  generalize ⁅w, b⁆ = z2 at *
  generalize ⁅a, v⁆ = z1 at *
  rw [h2 a, h1 (z2 * a * b * a⁻¹), h1 z2]
  simp only [mul_assoc]

theorem prod_ofFn_center_mul {Q : Type} [Group Q] : ∀ (n : ℕ) (c : Fin n → Subgroup.center Q) (f : Fin n → Q),
    (List.ofFn fun i => (c i : Q) * f i).prod = ((∏ i, c i : Subgroup.center Q) : Q) * (List.ofFn f).prod
  | 0, _, _ => by simp
  | n + 1, c, f => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_center_mul n (fun i => c i.succ) (fun i => f i.succ),
      List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, Subgroup.coe_mul]
    have h := Subgroup.mem_center_iff.1 (∏ i : Fin n, c i.succ).2 (f 0)
    generalize ((∏ i : Fin n, c i.succ : Subgroup.center Q) : Q) = C at *
    rw [mul_assoc, ← mul_assoc (f 0) C, h]
    simp only [mul_assoc]

section abs
variable {G : Type} [Group G] (L N : Subgroup G) [N.Normal]

def commutatorCentralMod : Prop := ∀ x : G, ∀ v ∈ L, ∀ t : G, ⁅⁅x, v⁆, t⁆ ∈ N

variable {L N}

theorem mk_commutator_mem_center (hc : commutatorCentralMod L N) (x : G) {v : G} (hv : v ∈ L) :
    QuotientGroup.mk' N ⁅x, v⁆ ∈ Subgroup.center (G ⧸ N) := by
  rw [Subgroup.mem_center_iff]
  intro q
  obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective N q
  symm
  rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).2 (hc x v hv t)

def centralCommutator₂ (hc : commutatorCentralMod L N) (x : G) (v : L) : Subgroup.center (G ⧸ N) :=
  ⟨QuotientGroup.mk' N ⁅x, (v : G)⁆, mk_commutator_mem_center hc x v.2⟩

theorem centralCommutator_mul_right (hc : commutatorCentralMod L N) (x : G) (v v' : L) :
    centralCommutator₂ hc x (v * v') = centralCommutator₂ hc x v * centralCommutator₂ hc x v' := by
  apply Subtype.ext
  show QuotientGroup.mk' N ⁅x, (v : G) * (v' : G)⁆ =
    QuotientGroup.mk' N ⁅x, (v : G)⁆ * QuotientGroup.mk' N ⁅x, (v' : G)⁆
  have e : ⁅x, (v : G) * (v' : G)⁆ = ⁅x, (v : G)⁆ * ((v : G) * ⁅x, (v' : G)⁆ * (v : G)⁻¹) := by
    simp only [commutatorElement_def]
    group
  rw [e, map_mul, map_mul, map_mul,
    Subgroup.mem_center_iff.1 (mk_commutator_mem_center hc x v'.2) (QuotientGroup.mk' N (v : G)), map_inv,
    mul_inv_cancel_right]

theorem centralCommutator_mul_left (hc : commutatorCentralMod L N) (x x' : G) (v : L) :
    centralCommutator₂ hc (x * x') v = centralCommutator₂ hc x v * centralCommutator₂ hc x' v := by
  rw [mul_comm]
  apply Subtype.ext
  show QuotientGroup.mk' N ⁅x * x', (v : G)⁆ =
    QuotientGroup.mk' N ⁅x', (v : G)⁆ * QuotientGroup.mk' N ⁅x, (v : G)⁆
  have e : ⁅x * x', (v : G)⁆ = (x * ⁅x', (v : G)⁆ * x⁻¹) * ⁅x, (v : G)⁆ := by
    simp only [commutatorElement_def]
    group
  rw [e, map_mul, map_mul, map_mul,
    Subgroup.mem_center_iff.1 (mk_commutator_mem_center hc x' v.2) (QuotientGroup.mk' N x), map_inv,
    mul_inv_cancel_right]

def centralCommutatorHomRight (hc : commutatorCentralMod L N) (x : G) : L →* Subgroup.center (G ⧸ N) :=
  MonoidHom.mk' (centralCommutator₂ hc x) (centralCommutator_mul_right hc x)

def centralCommutatorHomLeft (hc : commutatorCentralMod L N) (v : L) : G →* Subgroup.center (G ⧸ N) :=
  MonoidHom.mk' (fun x => centralCommutator₂ hc x v) (fun x x' => centralCommutator_mul_left hc x x' v)

theorem centralCommutatorHomRight_apply (hc : commutatorCentralMod L N) (x : G) (v : L) : centralCommutatorHomRight hc x v = centralCommutator₂ hc x v := rfl
theorem centralCommutatorHomLeft_apply (hc : commutatorCentralMod L N) (x : G) (v : L) : centralCommutatorHomLeft hc v x = centralCommutator₂ hc x v := rfl

theorem centralCommutator_eq_one_iff (hc : commutatorCentralMod L N) (x : G) (v : L) :
    centralCommutator₂ hc x v = 1 ↔ ⁅x, (v : G)⁆ ∈ N := by
  rw [← QuotientGroup.eq_one_iff, Subtype.ext_iff]
  rfl

def centralCommutatorProdHom (hc : commutatorCentralMod L N) {ι : Type} [Fintype ι] (x : ι → G) :
    (ι → L) →* Subgroup.center (G ⧸ N) :=
  ∏ i, (centralCommutatorHomRight hc (x i)).comp (Pi.evalMonoidHom (fun _ => L) i)

theorem centralCommutatorProdHom_apply (hc : commutatorCentralMod L N) {ι : Type} [Fintype ι] (x : ι → G) (V : ι → L) :
    centralCommutatorProdHom hc x V = ∏ i, centralCommutator₂ hc (x i) (V i) := by
  simp [centralCommutatorProdHom, MonoidHom.finsetProd_apply, centralCommutatorHomRight_apply]

theorem centralCommutator_mem_range_prodHom (hc : commutatorCentralMod L N) {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → G)
    (F : Subgroup G) (hF : ∀ f ∈ F, ∀ v ∈ L, ⁅f, v⁆ ∈ N)
    (hgen : Subgroup.closure (Set.range x) ⊔ F = ⊤) (t : G) (v : L) :
    centralCommutator₂ hc t v ∈ (centralCommutatorProdHom hc x).range := by
  have hK : (⊤ : Subgroup G) ≤ ⨅ v : L, (centralCommutatorProdHom hc x).range.comap (centralCommutatorHomLeft hc v) := by
    rw [← hgen]
    refine sup_le ((Subgroup.closure_le _).2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_iInf]
      intro v
      rw [Subgroup.mem_comap, centralCommutatorHomLeft_apply]
      refine ⟨Pi.mulSingle i v, ?_⟩
      rw [centralCommutatorProdHom_apply, Finset.prod_eq_single i]
      · rw [Pi.mulSingle_eq_same]
      · intro j _ hj
        rw [Pi.mulSingle_eq_of_ne hj]
        exact map_one (centralCommutatorHomRight hc (x j))
      · intro h
        exact absurd (Finset.mem_univ i) h
    · intro f hf
      rw [Subgroup.mem_iInf]
      intro v
      rw [Subgroup.mem_comap, centralCommutatorHomLeft_apply, (centralCommutator_eq_one_iff hc f v).2 (hF f hf v v.2)]
      exact one_mem _
  have := Subgroup.mem_iInf.1 (hK (Subgroup.mem_top t)) v
  rwa [Subgroup.mem_comap, centralCommutatorHomLeft_apply] at this

theorem exists_mk_eq_prod_centralCommutator (hc : commutatorCentralMod L N) {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → G)
    (F : Subgroup G) (hF : ∀ f ∈ F, ∀ v ∈ L, ⁅f, v⁆ ∈ N)
    (hgen : Subgroup.closure (Set.range x) ⊔ F = ⊤) {z : G} (hz : z ∈ ⁅L, (⊤ : Subgroup G)⁆) :
    ∃ V : ι → L, QuotientGroup.mk' N z = ((∏ i, centralCommutator₂ hc (x i) (V i) : Subgroup.center (G ⧸ N)) : G ⧸ N) := by
  have hle : ⁅L, (⊤ : Subgroup G)⁆ ≤
      (((centralCommutatorProdHom hc x).range.map (Subgroup.center (G ⧸ N)).subtype).comap (QuotientGroup.mk' N)) := by
    rw [Subgroup.commutator_le]
    intro v hv t _
    rw [← commutatorElement_inv]
    refine inv_mem ?_
    rw [Subgroup.mem_comap]
    exact ⟨centralCommutator₂ hc t ⟨v, hv⟩, centralCommutator_mem_range_prodHom hc x F hF hgen t ⟨v, hv⟩, rfl⟩
  obtain ⟨_, ⟨V, rfl⟩, hV⟩ := hle hz
  refine ⟨V, ?_⟩
  rw [← centralCommutatorProdHom_apply]
  exact hV.symm

end abs
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.FinitePGroupNormalForm
