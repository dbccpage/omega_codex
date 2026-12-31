import Gln.AnabelianGeometry.TeichmullerForms.LGroup.CuspLifting
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Cusps.FreeGroup
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Cusps.Letters

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
open Function SurfaceGroup

variable {g n N : ℕ} {α β : Aut (ProSurface g n)} {i j k : Fin n}

theorem η_injective : Injective (η (G := SurfaceGroup g (n + 1))) := by
  refine (injective_iff_map_eq_one _).2 fun x hx => by_contra fun h => ?_
  obtain ⟨Q, _, _, f, hf⟩ := Cusps.exists_finite_quotient ((Cusps.freeEquiv g n).map_ne_one_iff.2 h)
  let _ : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  exact hf (by simpa using congr(Completion.lift (f.comp (Cusps.freeEquiv g n).toMonoidHom) $hx))

theorem mem_inertia {x : ProSurface g n} : x ∈ inertia g i ↔ ∃ m, power (η (c i)) m = x := mem_closure_zpowers

theorem power_c_injective (hyp : 2 < 2 * g + n) (i : Fin n) : Injective (power (η (c (g := g) i))) := by
  obtain ⟨_, h, hi, _⟩ := Cusps.exists_liftsFreely hyp i i
  simpa only [Sum.elim_inr] using h.power_injective hi

theorem inertia_malnormal (hyp : 2 < 2 * g + n) {x γ : ProSurface g n} (hx : x ≠ 1)
    (hi : x ∈ inertia g i) (hj : γ * x * γ⁻¹ ∈ inertia g j) : i = j ∧ γ ∈ inertia g i := by
  obtain ⟨_, h, hiS, hjS⟩ := Cusps.exists_liftsFreely hyp i j
  have := h.malnormal hiS hjS (γ := γ) hx
  simp only [Sum.elim_inr, Sum.inr.injEq] at this
  exact this hi hj

namespace Cusps

theorem self_mem {G : Type} [Group G] (u : Completion G) : u ∈ (Subgroup.zpowers u).topologicalClosure :=
  subset_closure (Subgroup.mem_zpowers u)

theorem eq_one_of_zpow_eq {m : Completion (Multiplicative ℤ)} {p : ℤ} (h : m ^ p = η (.ofAdd 1)) {d : ℕ}
    [NeZero d] (hd : (d : ℤ) ∣ p) : d = 1 := by
  have := congr((Completion.lift (zpowersHom _ (Multiplicative.ofAdd (1 : ZMod d))) $h).toAdd)
  simpa [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd, ZMod.one_eq_zero_iff] using this.symm

theorem ne_one_of_power_injective {G : Type} [Group G] {u : Completion G} (h : Injective (power u)) : u ≠ 1 :=
  fun e => absurd (eq_one_of_zpow_eq (m := 1) (p := 0) (d := 2) (h (by simp [e])) (by simp)) (by decide)

theorem c_ne_one (hyp : 2 < 2 * g + n) (i : Fin n) : η (c (g := g) i) ≠ 1 :=
  ne_one_of_power_injective (power_c_injective hyp i)

theorem commute_of_mem {x y : ProSurface g n} (hx : x ∈ inertia g i) (hy : y ∈ inertia g i) : Commute x y := by
  obtain ⟨m, rfl⟩ := mem_inertia.1 hx
  obtain ⟨m', rfl⟩ := mem_inertia.1 hy
  exact denseRange_η.induction_on₂ (p := fun m m' => Commute (power (η (c (g := g) i)) m) (power (η (c i)) m'))
    (isClosed_eq (by fun_prop) (by fun_prop)) (by simp) m m'

theorem image_inertia {G F : Type} [Group G] [FunLike F (ProSurface g n) (Completion G)]
    [MonoidHomClass F _ _] [ContinuousMapClass F _ _] (f : F) (i : Fin n) :
    f '' inertia g i = Set.range (power (f (η (c i)))) := by
  ext; simp [mem_inertia]

theorem mapsCusp_iff_range : MapsCusp α i j ↔
    ∃ γ, Set.range (power (α (η (c i)))) = Set.range (power (γ * η (c j) * γ⁻¹)) := by
  simp only [MapsCusp, image_inertia]; rfl

theorem mapsCusp_iff_mem : MapsCusp α i j ↔ ∃ γ, ∀ x, γ⁻¹ * α x * γ ∈ inertia g j ↔ x ∈ inertia g i := by
  refine exists_congr fun γ => ?_
  rw [eq_comm, Set.ext_iff, (EquivLike.surjective α).forall]
  refine forall_congr' fun x => ?_
  rw [(EquivLike.injective α).mem_set_image,
    Set.mem_image_iff_of_inverse (inn γ).inv_apply_self (inn γ).apply_inv_self]
  rfl

end Cusps

theorem mem_zpowers_of_mem_inertia (hyp : 2 < 2 * g + n) {x : SurfaceGroup g n} (h : η x ∈ inertia g i) :
    x ∈ Subgroup.zpowers (c i) := by
  obtain _ | n := n
  · exact i.elim0
  have := IsFreeGroup.ofMulEquiv (Cusps.freeEquiv g n).symm
  obtain ⟨z, hz⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top ((inertia g i).comap η)).1 <|
    Cusps.isCyclic_of_isFreeGroup fun x y => Subtype.ext ((Cusps.commute_of_mem x.2 y.2).of_map η_injective)
  obtain ⟨p, hp : z ^ p = c i⟩ := hz.ge (Cusps.self_mem (η (c i)))
  obtain ⟨m, hm⟩ := mem_inertia.1 (hz.le (Subgroup.mem_zpowers z))
  have : NeZero p.natAbs := ⟨fun e => Cusps.c_ne_one hyp i (by simp [← hp, Int.natAbs_eq_zero.1 e])⟩
  have : p.natAbs = 1 := Cusps.eq_one_of_zpow_eq (m := m) (p := p)
    (power_c_injective hyp i (by rw [map_zpow, hm, ← map_zpow, hp]; simp)) (by simp)
  obtain rfl | rfl := Int.natAbs_eq_iff.1 this <;> simpa [← hp] using hz.ge h

theorem innerAut_injective (hyp : 2 < 2 * g + n) : Injective (inn (P := ProSurface g n)) := by
  obtain ⟨S, h, i, hi, j, hj, hij⟩ := Cusps.exists_liftsFreely_pair hyp
  refine (injective_iff_map_eq_one _).2 fun z hz => by_contra fun hz' => ?_
  have mem {l} (hl : l ∈ S) := (h.malnormal hl hl (γ := z) (Cusps.ne_one_of_power_injective (h.power_injective hl))
    (Cusps.self_mem _) (by rw [← innerAut_apply, hz]; exact Cusps.self_mem _)).2
  exact hij (h.malnormal hi hj (γ := 1) hz' (mem hi) (by simpa using mem hj)).1

theorem tripod_injective (hyp : 0 < 2 * g + n) : Injective (tripod (g := g) (n := n)) := by
  obtain ⟨_, h, hi, hj⟩ := Cusps.exists_liftsFreely (g := g) (by omega) (Fin.last n).castSucc (.last (n + 1))
  simpa only [tripod, Sum.elim_inr] using h.word_injective hi hj (by simp)

theorem mapsCusp_iff (hyp : 2 < 2 * g + n) :
    MapsCusp α i j ↔ ∃ γ m, α (η (c i)) = γ * power (η (c j)) m * γ⁻¹ := by
  refine Cusps.mapsCusp_iff_mem.trans (exists_congr fun γ => ⟨fun h => ?_, fun ⟨m, hm⟩ x => ?_⟩)
  · obtain ⟨m, hm⟩ := mem_inertia.1 ((h _).2 (Cusps.self_mem _))
    exact ⟨m, by simp [hm, mul_assoc]⟩
  let β := (inn γ)⁻¹ * α
  have hc : β (η (c i)) ∈ inertia g j := mem_inertia.2 ⟨m, by simp [β, hm, mul_assoc]⟩
  refine ⟨fun (hx : β x ∈ _) => ?_, fun hx => ?_⟩
  · refine (inertia_malnormal (j := i) hyp (Cusps.c_ne_one hyp i) (Cusps.self_mem _) ?_).2
    rw [((Cusps.commute_of_mem hx hc).of_map (EquivLike.injective β)).mul_inv_cancel]
    exact Cusps.self_mem _
  · exact Subgroup.topologicalClosure_minimal _ (t := (inertia g j).comap β.hom.1) (Subgroup.zpowers_le.2 hc)
      ((Subgroup.isClosed_topologicalClosure _).preimage (map_continuous β)) hx

theorem mapsCusp_hatAut {f : MulAut (SurfaceGroup g n)} (h : IsConj (c j) (f (c i))) :
    MapsCusp (hatAut f) i j :=
  let ⟨γ, h⟩ := isConj_iff.1 h
  Cusps.mapsCusp_iff_range.2 ⟨η γ, by simp [← h]⟩

theorem mapsCusp_innerAut (γ : ProSurface g n) (i : Fin n) : MapsCusp (inn γ) i i := ⟨γ, rfl⟩

theorem MapsCusp.mul (hα : MapsCusp α j k) (hβ : MapsCusp β i j) : MapsCusp (α * β) i k := by
  obtain ⟨γ, hγ⟩ := Cusps.mapsCusp_iff_mem.1 hα
  obtain ⟨δ, hδ⟩ := Cusps.mapsCusp_iff_mem.1 hβ
  exact Cusps.mapsCusp_iff_mem.2 ⟨α δ * γ, fun x => by rw [← hδ, ← hγ]; simp [mul_assoc]⟩

theorem MapsCusp.inv (hα : MapsCusp α i j) : MapsCusp α⁻¹ j i := by
  obtain ⟨γ, hγ⟩ := Cusps.mapsCusp_iff_mem.1 hα
  exact Cusps.mapsCusp_iff_mem.2 ⟨α⁻¹ γ⁻¹, fun x => by rw [← hγ]; simp [mul_assoc]⟩

theorem MapsCusp.unique (hyp : 2 < 2 * g + n) (h : MapsCusp α i j) (h' : MapsCusp α i k) : j = k := by
  obtain ⟨γ, hγ⟩ := Cusps.mapsCusp_iff_mem.1 (h'.mul h.inv)
  exact (inertia_malnormal (γ := γ⁻¹) hyp (Cusps.c_ne_one hyp j) (Cusps.self_mem _)
    (by simpa using (hγ _).2 (Cusps.self_mem _))).1

theorem isClosed_mapsCusp (i j : Fin n) : IsClosed {α : Aut (ProSurface g n) | MapsCusp α i j} := by
  have closed (i j : Fin n) : IsClosed {α : Aut (ProSurface g n) | ∀ x ∈ inertia g i, α x ∈ inertia g j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun x _ => (Subgroup.isClosed_topologicalClosure _).preimage (Aut.continuous_apply x)
  have cont : Continuous fun p : Aut (ProSurface g n) × ProSurface g n => (inn p.2)⁻¹ * p.1 := by fun_prop
  have key (β : Aut (ProSurface g n)) : (∀ x, β x ∈ inertia g j ↔ x ∈ inertia g i) ↔
      (∀ x ∈ inertia g i, β x ∈ inertia g j) ∧ ∀ x ∈ inertia g j, β⁻¹ x ∈ inertia g i :=
    ⟨fun h => ⟨fun x => (h x).2, fun x hx => (h _).1 (by simpa)⟩,
      fun h x => ⟨fun hx => by simpa using h.2 _ hx, h.1 x⟩⟩
  convert isClosedMap_fst_of_compactSpace _ (((closed i j).inter (closed j i).inv).preimage cont)
  exact Set.ext fun α => Cusps.mapsCusp_iff_mem.trans
    ⟨fun ⟨γ, h⟩ => ⟨(α, γ), (key _).1 h, rfl⟩, fun ⟨p, h, e⟩ => ⟨p.2, e ▸ (key _).2 h⟩⟩

theorem Cusps.braids_subset {h : n ≤ N} {S : Set (Aut (ProSurface g N))} (hS : IsClosed S)
    (hf : ∀ f ∈ BraidGroup g h, hatAut f ∈ S) : (braids g h : Set _) ⊆ S :=
  closure_minimal (Set.image_subset_iff.2 hf) hS

theorem keepsCusps_of_mem_braids {h : n ≤ N} {p} (hp : p ∈ braids g h) : KeepsCusps p :=
  fun i => Cusps.braids_subset (isClosed_mapsCusp i i) (fun _ hf => mapsCusp_hatAut (hf.1 i)) hp

theorem innerAut_mem_braids (h : n ≤ N) (γ : ProSurface g N) : inn γ ∈ braids g h :=
  denseRange_η.induction_on (p := (inn · ∈ braids g h)) γ
    ((Subgroup.isClosed_topologicalClosure _).preimage continuous_innerAut) fun γ =>
    subset_closure ⟨MulAut.conj γ, ⟨fun _ => isConj_iff.2 ⟨γ, rfl⟩, fill h γ, by simp⟩, hatAut_conj γ⟩

theorem Cusps.exists_semiconj {M : ℕ} {h : n ≤ N} (r : ProSurface g N →ₜ* ProSurface g M)
    {S : Set (Aut (ProSurface g M))} (hS : IsClosed S)
    (hf : ∀ f ∈ BraidGroup g h, ∃ q ∈ S, ∀ x, r (η (f x)) = q (r (η x))) {p} (hp : p ∈ braids g h) :
    ∃ q ∈ S, ∀ x, r (p x) = q (r x) := by
  have : IsClosed {p : Aut (ProSurface g N) × Aut (ProSurface g M) | ∀ x, r (p.1 x) = p.2 (r x)} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (by fun_prop) (by fun_prop)
  obtain ⟨p, h, rfl⟩ := Cusps.braids_subset (isClosedMap_fst_of_compactSpace _ ((hS.preimage continuous_snd).inter this))
    (fun f h => let ⟨q, hq, e⟩ := hf f h; ⟨(hatAut f, q), ⟨hq, Completion.ext (by simpa using e)⟩, rfl⟩) hp
  exact ⟨p.2, h⟩

theorem fill_of_mem_braids {h : n ≤ N} {p} (hp : p ∈ braids g h) :
    ∃ γ, ∀ x, hat (fill h) (p x) = γ * hat (fill h) x * γ⁻¹ := by
  simpa using Cusps.exists_semiconj (hat (fill h)) (isCompact_range continuous_innerAut).isClosed
    (fun f ⟨_, γ, hγ⟩ => ⟨_, ⟨η γ, rfl⟩, by simp [hγ]⟩) hp

namespace Cusps

theorem surfaceWord_comp {G : Type} [Group G] (u v : Fin g → G) (w : Fin N → G) (e : Fin n ↪o Fin N)
    (h : ∀ i ∉ Set.range e, w i = 1) : AnabelianReciprocityLaw.surfaceWord u v (fun i => w (e i)) = AnabelianReciprocityLaw.surfaceWord u v w := by
  have h₁ : (List.finRange n).map e = (List.finRange N).filter (· ∈ Set.range e) :=
    List.Pairwise.eq_of_mem_iff (r := (· < ·)) ((List.sortedLT_finRange n).pairwise.map e e.strictMono)
      ((List.sortedLT_finRange N).pairwise.filter _) (by simp)
  have h₂ (L : List (Fin N)) : ((L.filter (· ∈ Set.range e)).map w).prod = (L.map w).prod := by
    induction L with
    | nil => rfl
    | cons i L ih => by_cases hi : i ∈ Set.range e <;> simp [-Set.mem_range, hi, ih, h]
  simp only [AnabelianReciprocityLaw.surfaceWord, List.ofFn_eq_map, ← h₂ (List.finRange N), ← h₁, List.map_map, comp_def]

structure IsFilling (e : Fin n ↪o Fin N) (f : SurfaceGroup g N →* SurfaceGroup g n) : Prop where
  map_a : ∀ i, f (a i) = a i
  map_b : ∀ i, f (b i) = b i
  map_c : ∀ i, f (c (e i)) = c i
  map_eq_one : ∀ i ∉ Set.range e, f (c i) = 1

theorem notMem_range_castLE (h : n ≤ N) (i : Fin N) : i ∉ Set.range (Fin.castLEOrderEmb h) ↔ n ≤ i.1 :=
  congr(i ∉ $(Fin.range_castLE h)).to_iff.trans (by simp)

theorem isFilling_fill (h : n ≤ N) : IsFilling (g := g) (Fin.castLEOrderEmb h) (fill h) :=
  ⟨by simp, by simp, by simp, fun i hi => by simp [((notMem_range_castLE h i).1 hi).not_gt]⟩

theorem map_eq_one_of_mapsCusp (h : MapsCusp α i j) (r : ProSurface g n →ₜ* ProSurface g N)
    (hr : r (η (c j)) = 1) : r (α (η (c i))) = 1 := by
  obtain ⟨γ, h⟩ := h
  obtain ⟨x, hx, e⟩ := h.subset ⟨_, self_mem _, rfl⟩
  have : r x = 1 := Subgroup.topologicalClosure_minimal _ (t := r.ker) (Subgroup.zpowers_le.2 hr)
    (isClosed_singleton.preimage r.continuous) hx
  simp [← e, this]

namespace IsFilling
variable {e : Fin n ↪o Fin N} {f : SurfaceGroup g N →* SurfaceGroup g n} (hf : IsFilling e f)
include hf

theorem surjective : Surjective f :=
  mem_of_generators f.range (fun i => ⟨_, hf.map_a i⟩) (fun i => ⟨_, hf.map_b i⟩) fun i => ⟨_, hf.map_c i⟩

theorem exists_factor {G : Type} [Group G] (r : SurfaceGroup g N →* G) (hr : ∀ i ∉ Set.range e, r (c i) = 1) :
    ∃ r' : SurfaceGroup g n →* G, ∀ x, r' (f x) = r x := by
  let r' := lift (r <| a ·) (r <| b ·) (r <| c <| e ·)
    (by rw [surfaceWord_comp _ _ (r <| c ·) e hr, ← map_surfaceWord, relation, map_one])
  have : r'.comp f = r := by
    refine hom_ext (by simp [r', hf.map_a]) (by simp [r', hf.map_b]) fun i => ?_
    obtain ⟨i, rfl⟩ | hi := em (i ∈ Set.range e)
    · simp [r', hf.map_c]
    · simp [hf.map_eq_one i hi, hr i hi]
  exact ⟨r', DFunLike.congr_fun this⟩

theorem ker_eq : f.ker = Subgroup.normalClosure (c '' (Set.range e)ᶜ) := by
  refine le_antisymm (fun x (hx : f x = 1) => ?_)
    (Subgroup.normalClosure_le_normal (Set.image_subset_iff.2 hf.map_eq_one))
  obtain ⟨r, hr⟩ := hf.exists_factor (QuotientGroup.mk' (Subgroup.normalClosure (c '' (Set.range e)ᶜ)))
    fun i hi => (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨i, hi, rfl⟩)
  simpa [hx] using (hr x).symm

theorem exists_aut (β : Aut (ProSurface g N)) (σ : Equiv.Perm (Fin N))
    (hσ : ∀ i, σ i ∈ Set.range e ↔ i ∈ Set.range e) (hβ : ∀ i ∉ Set.range e, MapsCusp β i (σ i)) :
    ∃ α : Aut (ProSurface g n), ∀ x, hat f (β x) = α (hat f x) := by
  have key (β : Aut (ProSurface g N)) (h : ∀ i ∉ Set.range e, ∃ j ∉ Set.range e, MapsCusp β i j) {x}
      (hx : hat f x = 1) : hat f (β x) = 1 := by
    obtain ⟨r, hr : ∀ x, r (f x) = hat f (β (η x))⟩ := hf.exists_factor (((hat f).comp β.hom).1.comp η) fun i hi =>
      let ⟨j, hj, h⟩ := h i hi
      map_eq_one_of_mapsCusp h (hat f) (by simp [hf.map_eq_one j hj])
    have : ∀ x, hat f (β x) = Completion.lift r (hat f x) := Completion.ext (by simp [hr])
    rw [this, hx, map_one]
  refine Aut.exists_quotient _ (hat_surjective hf.surjective) β fun x =>
    ⟨fun hx => ?_, key β fun i hi => ⟨_, mt (hσ i).1 hi, hβ i hi⟩⟩
  simpa using key β⁻¹ (σ.surjective.forall.2 fun i hi => ⟨i, mt (hσ i).2 hi, (hβ i (mt (hσ i).2 hi)).inv⟩) hx

theorem mapsCusp {β : Aut (ProSurface g N)} (hβ : MapsCusp β (e i) (e j))
    (hα : ∀ x, hat f (β x) = α (hat f x)) : MapsCusp α i j := by
  obtain ⟨γ, h⟩ := mapsCusp_iff_range.1 hβ
  exact mapsCusp_iff_range.2 ⟨hat f γ, by
    simpa [← Set.range_comp, comp_def, hα, hf.map_c] using congr(hat f '' $h)⟩

end IsFilling
end Cusps

theorem ker_fill (h : n ≤ N) : (fill (g := g) h).ker = Subgroup.normalClosure (c '' {i | n ≤ i.1}) := by
  simp only [(Cusps.isFilling_fill h).ker_eq, Set.compl_def, Cusps.notMem_range_castLE]

theorem exists_fill (h : n ≤ N) (β : Aut (ProSurface g N)) (hβ : ∀ i : Fin N, n ≤ i.1 → MapsCusp β i i) :
    ∃ α : Aut (ProSurface g n), ∀ x, hat (fill h) (β x) = α (hat (fill h) x) :=
  (Cusps.isFilling_fill h).exists_aut β 1 (fun _ => .rfl) fun i hi => hβ i ((Cusps.notMem_range_castLE h i).1 hi)

theorem MapsCusp.of_fill (h : n ≤ N) {β : Aut (ProSurface g N)} (hβ : MapsCusp β (i.castLE h) (j.castLE h))
    (hα : ∀ x, hat (fill h) (β x) = α (hat (fill h) x)) : MapsCusp α i j :=
  (Cusps.isFilling_fill h).mapsCusp hβ hα

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
