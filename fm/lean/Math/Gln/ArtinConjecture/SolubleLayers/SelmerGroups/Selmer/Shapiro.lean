import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Induced
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Basic

open Matrix Topology

namespace ArtinSoluble.Selmer

variable {p : ℕ} {A R ι ι' σ : Type} [CommRing A] [CommRing R] [Algebra A R]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype σ] {S Z S' Z' : Set (Place p)}

theorem selIdeal_le_of {K L : Subgroup (𝔾 p)} {ρ : MatRep K ι R} {ρ' : MatRep L ι' R}
    (h : ∀ (M : Type) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M], ∀ b ∈ ρ.H1 A S Z M,
      ∃ b' ∈ ρ'.H1 A S' Z' M, ∀ N : Submodule R M, (∀ t i, b' t i ∈ N) → ∀ t i, b t i ∈ N) :
    ρ'.selmerDetIdeal A S' Z' ≤ ρ.selmerDetIdeal A S Z := by
  refine sInf_le_sInf ?_
  rintro _ ⟨M, _, _, _, _, b, hb, hs, rfl⟩
  obtain ⟨b', hb', h⟩ := h M b hb
  refine ⟨M, _, _, _, ‹_›, b', hb', eq_top_iff.2 (hs ▸ Submodule.span_le.2 ?_), rfl⟩
  rintro _ ⟨t, i, rfl⟩
  exact h _ (fun t i => Submodule.subset_span (by exact ⟨t, i, rfl⟩)) t i

theorem selIdeal_conj_le {K L : Subgroup (𝔾 p)} (ρ : MatRep K ι R) (g : 𝔾 p) (h : ∀ x ∈ L, g * x * g⁻¹ ∈ K)
    (hS : ∀ w, g • w ∈ S ↔ w ∈ S') (hZ : ∀ w, g • w ∈ Z ↔ w ∈ Z') :
    (ρ.conj g h).selmerDetIdeal A S' Z' ≤ ρ.selmerDetIdeal A S Z := by
  refine selIdeal_le_of fun M _ _ _ _ b hb => ⟨fun t => b (g • t.1, g • t.2), ?_, fun N hN t i => by
    simpa using hN (g⁻¹ • t.1, g⁻¹ • t.2) i⟩
  have e : ∀ (x : L) (z : Place p), g • x • z = (⟨_, h x x.2⟩ : K) • g • z := fun x z => by
    simp [Subgroup.smul_def, mul_smul]
  have hb : IsSymbol _ _ _ _ b := hb
  refine ⟨fun z z' hz => hb.zero _ _ (by simpa only [hZ] using hz),
    fun z a z' a' z'' a'' => hb.add _ ((hZ _).2 a) _ ((hZ _).2 a') _ ((hZ _).2 a''), fun x z z' => ?_,
    fun z a x ⟨w, hw, hx⟩ => ?_, fun z a => ?_⟩ <;> simp only [e]
  · exact hb.equiv _ _ _
  · exact hb.unr _ ((hZ _).2 a) _ ⟨g • w, by rwa [hS], Place.conj_mem_I_smul.2 hx⟩
  · exact (hb.cont _ ((hZ _).2 a)).comp (by fun_prop)

theorem selIdeal_conj' {K L : Subgroup (𝔾 p)} (ρ : MatRep K ι R) (g : 𝔾 p) (h : ∀ x, g * x * g⁻¹ ∈ K ↔ x ∈ L)
    (hS : ∀ w, g • w ∈ S ↔ w ∈ S') (hZ : ∀ w, g • w ∈ Z ↔ w ∈ Z') :
    (ρ.conj g fun x => (h x).2).selmerDetIdeal A S' Z' = ρ.selmerDetIdeal A S Z := by
  refine le_antisymm (selIdeal_conj_le ρ g _ hS hZ) ?_
  have h' : ∀ x ∈ K, g⁻¹ * x * g⁻¹⁻¹ ∈ L := fun x hx => (h _).1 (by simpa [mul_assoc] using hx)
  have e : (ρ.conj g fun x => (h x).2).conj g⁻¹ h' = ρ :=
    MonoidHom.ext fun x => congrArg ρ (Subtype.ext (show g * (g⁻¹ * x * g⁻¹⁻¹) * g⁻¹ = x by group))
  conv_lhs => rw [← e]
  exact selIdeal_conj_le _ _ _ (fun w => by simp [← hS]) fun w => by simp [← hZ]

variable {K L : LimitField p} {t : σ → 𝔾 p} (ht : IsCosetReps K.toSubgroup L t)

include ht in
theorem isCont_glue {X : Type} [AddCommGroup X] [Module A X] (f : 𝔾 p → X)
    (h : ∀ k ∈ K.toSubgroup, IsCont A fun l : L.toSubgroup => f (l * k)) : IsCont A fun g : K.toSubgroup => f g := by
  choose N hN hm hc using fun i => h _ (inv_mem (ht.mem i))
  have hs : ∀ g : K.toSubgroup, ∃ i, g * t i ∈ L.toSubgroup := fun g =>
    (ht.surj _ (inv_mem g.2)).imp fun i hi => by simpa using inv_mem hi
  refine ⟨⨆ i, N i, Submodule.fg_iSup _ hN, fun g => ?_, fun n g => ?_⟩ <;> obtain ⟨i, hi⟩ := hs g
  · exact le_iSup N i (by simpa using hm i ⟨_, hi⟩)
  · have h1 : ∀ᶠ x in 𝓝 (g * t i), f (x * (t i)⁻¹) - f (g * t i * (t i)⁻¹) ∈ Ring.jacobson A ^ n • N i :=
      (L.isOpen.isOpenMap_subtype_val.nhds_le ⟨_, hi⟩) (hc i n ⟨_, hi⟩)
    have h2 : Continuous fun x : K.toSubgroup => x * t i := by fun_prop
    filter_upwards [(h2.tendsto g).eventually h1] with x hx
    exact Submodule.smul_mono le_rfl (le_iSup N i) (by simpa using hx)

theorem conj_inertia (hS : IsStable K S) (hu : UnramOutside K L S) {g : K.toSubgroup} (hg : g ∈ inertiaOff K S)
    {k : 𝔾 p} (hk : k ∈ K.toSubgroup) : ∃ l ∈ inertiaOff L.toSubgroup S, (g : 𝔾 p) = k * l * k⁻¹ := by
  obtain ⟨w, hw, hg⟩ := hg
  have h1 : k⁻¹ • w ∉ S := by rwa [hS.smul_mem_iff (inv_mem hk)]
  have h2 : k⁻¹ * g * k⁻¹⁻¹ ∈ (k⁻¹ • w).I := Place.conj_mem_I_smul.2 hg
  exact ⟨⟨_, hu _ h1 (Subgroup.mem_inf.2 ⟨h2, mul_mem (mul_mem (inv_mem hk) g.2) (inv_mem (inv_mem hk))⟩)⟩, ⟨_, h1, h2⟩, by group⟩

variable [DecidableEq σ] {r : MatRep L.toSubgroup ι R}

theorem isRep_induce' (hS : IsStable K S) (hu : UnramOutside K L S) (hr : r.IsRep A S) : (r.induce ht).IsRep A S := by
  refine ⟨hr.p_mem, fun i j => ?_, fun g hg => ?_⟩
  · refine (isCont_glue (A := A) ht (fun g => r.extZero g i.2 j.2) fun k _ => ?_).comp
      (f := fun g : K.toSubgroup => ⟨_, ht.mem i.1⟩⁻¹ * (g * ⟨_, ht.mem j.1⟩)) (by fun_prop)
    refine (IsCont.sum Finset.univ fun a _ => (hr.cont i.2 a).mul (.const (r.extZero k a j.2))).congr fun l => ?_
    rw [r.extZero_mul (.inl l.2), r.extZero_of_mem l.2]; rfl
  · rw [← (r.induce ht).map_one]
    ext i j
    obtain ⟨l, hl, e⟩ := conj_inertia hS hu hg (ht.mem j.1)
    rw [MatRep.induce_apply, MatRep.induce_apply, e, inv_mul_cancel_right, ← mul_assoc, r.extZero_mul (.inr l.2),
      r.extZero_of_mem l.2, hr.unr l hl]
    simp

theorem selIdeal_induce' (hS : IsStable K S) (hZ : IsStable K Z) (hu : UnramOutside K L S) :
    (r.induce ht).selmerDetIdeal A S Z = r.selmerDetIdeal A S Z := by
  let e : 𝔾 p → Matrix ι (σ × ι) R := fun g => of fun a j => r.extZero (g * t j.1) a j.2
  have hs : ∀ g ∈ K.toSubgroup, ∃ i, g * t i ∈ L.toSubgroup := fun g hg =>
    (ht.surj _ (inv_mem hg)).imp fun i hi => by simpa using inv_mem hi
  have he : ∀ {M : Type} [AddCommGroup M] [Module R M] (x : σ × ι → M) g i (h : g * t i ∈ L.toSubgroup),
      mvec (e g) x = mvec (r ⟨_, h⟩) fun a => x (i, a) := fun x g i h => by
    ext a
    simp only [mvec, Fintype.sum_prod_type, e, of_apply]
    rw [Fintype.sum_eq_single i fun j hj => ?_, r.extZero_of_mem h]
    rw [r.extZero_of_notMem fun h' => hj (ht.inj _ _ (by simpa [mul_assoc] using mul_mem (inv_mem h') h))]
    simp
  have hl : ∀ (l : L.toSubgroup) g, r l * e g = e (l * g) := fun l g => by
    ext a j
    simp only [e, of_apply, mul_assoc, r.extZero_mul (.inl l.2), r.extZero_of_mem l.2]; rfl
  have h1 : ∀ {M : Type} [AddCommGroup M] [Module R M] (x : σ × ι → M) (g : K.toSubgroup),
      mvec (e 1) (mvec (r.induce ht g) x) = mvec (e g) x := fun x g => by
    obtain ⟨i, hi⟩ := hs 1 (one_mem _)
    rw [he _ _ _ hi, show (fun a => mvec (r.induce ht g) x (i, a)) = mvec (e ((t i)⁻¹ * g)) x by
      ext; simp [mvec, e, mul_assoc], ← matVec_mul, hl]
    simp
  have hz : ∀ i z, (t i)⁻¹ • z ∈ Z ↔ z ∈ Z := fun i z => hZ.smul_mem_iff (inv_mem (ht.mem i))
  apply le_antisymm <;> refine selIdeal_le_of fun M _ _ _ _ b (hb : IsSymbol _ _ _ _ b) => ?_
  · let B : Place p × Place p → σ × ι → M := fun z j => b ((t j.1)⁻¹ • z.1, (t j.1)⁻¹ • z.2) j.2
    have hB : ∀ g ∈ K.toSubgroup, ∀ z, b (g • z.1, g • z.2) = mvec (e g) (B z) := fun g hg z => by
      obtain ⟨i, hi⟩ := hs g hg
      rw [he _ _ _ hi]
      simpa [Subgroup.smul_def, mul_smul] using hb.equiv ⟨_, hi⟩ ((t i)⁻¹ • z.1) ((t i)⁻¹ • z.2)
    refine ⟨B, ⟨fun z z' h => funext fun j => congrFun (hb.zero _ _ (by simpa only [hz] using h)) j.2,
      fun z a z' a' z'' a'' => funext fun j =>
        congrFun (hb.add _ ((hz j.1 _).2 a) _ ((hz j.1 _).2 a') _ ((hz j.1 _).2 a'')) j.2,
      fun g z z' => funext fun j => ?_, fun z a g hg => funext fun j => ?_, fun z a => .pi fun j => ?_⟩, fun N hN z i => ?_⟩
    · simpa [B, mvec, e, Subgroup.smul_def, mul_smul, mul_assoc] using
        congrFun (hB _ (mul_mem (inv_mem (ht.mem j.1)) g.2) (z, z')) j.2
    · obtain ⟨l, hl, e⟩ := conj_inertia hS hu hg (ht.mem j.1)
      simpa [B, Subgroup.smul_def, e, mul_smul] using congrFun (hb.unr _ ((hz j.1 _).2 a) l hl) j.2
    · refine (((isCont_glue (A := A) ht (fun g => b ((t j.1)⁻¹ • z, g • z)) fun k hk => ?_).comp
        (f := fun g : K.toSubgroup => ⟨_, ht.mem j.1⟩⁻¹ * g) (by fun_prop)).apply j.2).congr fun g => by
          simp [B, Subgroup.smul_def, mul_smul]
      refine ((IsCont.const (b ((t j.1)⁻¹ • z, k • z))).add (hb.cont _ (hZ k hk z a))).congr fun l => ?_
      rw [mul_smul]
      exact hb.add _ ((hz _ _).2 a) _ (hZ k hk z a) _ (hZ _ (ht.le l.2) _ (hZ k hk z a))
    · rw [show b z = mvec (e 1) (B z) by simpa using hB 1 (one_mem _) z]
      exact N.sum_mem fun j _ => N.smul_mem _ (hN _ _)
  · let inc := Subgroup.inclusion ht.le
    refine ⟨fun z => matVecLin M (e 1) (b z), ⟨fun z z' h => by simp only [hb.zero z z' h, map_zero],
      fun z a z' a' z'' a'' => by simp only [← map_add, hb.add z a z' a' z'' a''], fun l z z' => ?_,
      fun z a l hl => (congrArg _ (hb.unr z a (inc l) hl)).trans (map_zero _),
      fun z a => ((hb.cont z a).comp (f := inc) (continuous_inclusion ht.le)).map ((matVecLin M (e 1)).restrictScalars A)⟩,
      fun N hN z j => ?_⟩
    · refine (congrArg _ (hb.equiv (inc l) z z')).trans ((h1 _ _).trans ?_)
      rw [MatRep.tensor_apply, matVecLin_apply, ← matVec_mul, hl, mul_one]; rfl
    · let g : K.toSubgroup := ⟨_, inv_mem (ht.mem j.1)⟩
      have := hN (g • z.1, g • z.2) j.2
      have hg : g * t j.1 = 1 := inv_mul_cancel _
      beta_reduce at this
      rwa [hb.equiv, MatRep.tensor_apply, matVecLin_apply, h1, he _ _ j.1 (hg ▸ one_mem _), ← r.extZero_of_mem, hg,
        r.extZero_one, matVec_one] at this

end ArtinSoluble.Selmer
