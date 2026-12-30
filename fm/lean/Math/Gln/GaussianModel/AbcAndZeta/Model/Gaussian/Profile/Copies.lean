import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Profile.Basic

open Finset Filter Function
open scoped NNReal

noncomputable section

namespace Discrete

variable {ι : Type} (e : ℕ ↪ ℕ) (a : Fin 2) {J D : Finset Site}

def relabelSite : Site ↪ Site := .prodMap (.refl _) e

def relabel (ω : SampleSpace) : SampleSpace := fun n => ω (relabelSite e n)

def indexCopy : ℕ ↪ ℕ := ⟨(2 * · + a), fun _ => by grind⟩

abbrev siteCopy : Site ↪ Site := relabelSite (indexCopy a)

abbrev restrictCopy : SampleSpace → SampleSpace := relabel (indexCopy a)

theorem exists_siteCopy_eq (n : Site) : ∃ a m, siteCopy a m = n :=
  ⟨.ofNat 2 n.2, (n.1, n.2 / 2), Prod.ext rfl (Nat.div_add_mod ..)⟩

theorem forall_site {p : Site → Prop} : (∀ n, p n) ↔ ∀ a m, p (siteCopy a m) :=
  ⟨fun h _ _ => h _, fun h n => (exists_siteCopy_eq n).elim fun a ⟨m, eq⟩ => eq ▸ h a m⟩

variable {a} in
theorem siteCopy_inj {b : Fin 2} {m n : Site} : siteCopy a m = siteCopy b n ↔ a = b ∧ m = n := by
  change (m.1, 2 * m.2 + a) = (n.1, 2 * n.2 + b) ↔ _
  grind

theorem disjoint_map_siteCopy : Disjoint (J.map (siteCopy 0)) (D.map (siteCopy 1)) :=
  disjoint_left.2 (by simp [siteCopy_inj, -Prod.forall, -Prod.exists])

def copies : SampleSpace ≃ (Fin 2 → SampleSpace) :=
  let sites : (Σ _ : Fin 2, Site) ≃ Site := .ofBijective (fun x => siteCopy x.1 x.2)
    ⟨fun _ _ eq => by simpa [Sigma.ext_iff, siteCopy_inj] using eq,
      forall_site.2 fun a n => ⟨⟨a, n⟩, rfl⟩⟩
  (Equiv.piCongrLeft _ sites).symm.trans (.piCurry fun _ => Discrete.Symbol)

theorem exists_smul_iInf_comap (g : Fin 2 → LocalPerm) : ∃ k : LocalPerm, ∀ P : Fin 2 → Setoid _,
    k • ⨅ a, (P a).comap (restrictCopy a) = ⨅ a, (g a • P a).comap (restrictCopy a) := by
  choose D hg using fun a => (g a)⁻¹.exists_mem_localPermsOn
  let k : Equiv.Perm SampleSpace := copies.symm.permCongr (.piCongrRight fun a => (g a).1.symm)
  have acts (a ω n) : k ω (siteCopy a n) = (g a).1.symm (restrictCopy a ω) n :=
    congrFun₂ (copies.apply_symm_apply _) a n
  let I := univ.biUnion fun a => (D a).map (siteCopy a)
  have mem {a n} : siteCopy a n ∈ I ↔ n ∈ D a := by simp [I, siteCopy_inj, -Prod.exists]
  have outside (ω) : ∀ n ∉ I, k ω n = ω n :=
    forall_site.2 fun a n hn => (acts ..).trans ((hg a).apply_of_notMem _ n (mt mem.2 hn))
  have inside (ω ω') (agree : ∀ n ∈ I, ω n = ω' n) : ∀ n ∈ I, k ω n = k ω' n :=
    forall_site.2 fun a n hn => by
      rw [acts, acts]
      exact congrFun ((hg a).dependsOn fun m hm => agree (siteCopy a m) (mem.2 hm)) ⟨n, mem.1 hn⟩
  have isLocal : IsLocalPermOn k I :=
    ⟨outside, fun _ _ agree => funext fun n => inside _ _ agree n n.2⟩
  let inverse : LocalPerm := (⟨k, I, isLocal⟩ : LocalPerm)⁻¹
  have moved (a) (P : Setoid _) :
      inverse • P.comap (restrictCopy a) = (g a • P).comap (restrictCopy a) :=
    congrArg P.comap (funext₂ (acts a))
  exact ⟨inverse, fun P => by simp only [smul_iInf, moved]⟩

theorem symbol_congr (ω : SampleSpace) {q l l'} (eq : l = l') : ω (q, l) = ω (q, l') := eq ▸ rfl

variable (D) in
def RelabelsOn (g : LocalPerm) : Prop := ∃ σ : ℕ+ → Equiv.Perm ℕ,
  (∀ ω n, g.1.symm ω n = ω (n.1, σ n.1 n.2)) ∧ ∀ n ∈ D, σ n.1 n.2 = e n.2

variable (D) in
theorem exists_relabelsOn : ∃ g, RelabelsOn e D g := by
  let I := D ∪ D.map (relabelSite e)
  have extend (q) : ∃ σ : Equiv.Perm {l // (q, l) ∈ I}, ∀ l, (q, l) ∈ D → σ.ofSubtype l = e l := by
    have : Finite {l // (q, l) ∈ D} := D.finite_toSet.preimage (Prod.mk_right_injective q).injOn
    let incl (l : {l // (q, l) ∈ D}) : {l // (q, l) ∈ I} := ⟨l, mem_union_left _ l.2⟩
    let copy (l : {l // (q, l) ∈ D}) : {l // (q, l) ∈ I} :=
      ⟨e l, mem_union_right _ (mem_map_of_mem _ l.2)⟩
    obtain ⟨σ, hσ : ∀ l, σ (incl l) = copy l⟩ := Equiv.Perm.exists_extending_pair incl copy
      (fun _ => by grind) fun _ => by simp [copy, Subtype.ext_iff]
    exact ⟨σ, fun l hl => (σ.ofSubtype_apply_of_mem _).trans congr($(hσ ⟨l, hl⟩))⟩
  choose σ copied using extend
  let π := Equiv.prodCongrRight fun q => (σ q).ofSubtype
  have outside (ω : SampleSpace) (n) (hn : n ∉ I) : ω (π n) = ω n :=
    symbol_congr ω ((σ _).ofSubtype_apply_of_not_mem hn)
  have inside (n : I) : π n ∈ I := ((σ _).ofSubtype_apply_mem_iff_mem _).2 n.2
  have isLocal : IsLocalPermOn (π.piCongrLeft Discrete.Symbol).symm I :=
    ⟨outside, fun ω ω' agree => funext fun n => agree (π n) (inside n)⟩
  let read : LocalPerm := ⟨(π.piCongrLeft Discrete.Symbol).symm, I, isLocal⟩
  have moved (ω n) : read⁻¹.1.symm ω n = ω (π n) := rfl
  exact ⟨read⁻¹, fun q => (σ q).ofSubtype, moved, fun n => copied n.1 n.2⟩

def relabelFilter : Filter LocalPerm := atTop.map fun D => (exists_relabelsOn e D).choose

instance : (relabelFilter e).NeBot := map_neBot

abbrev copyFilter : Filter LocalPerm := relabelFilter (indexCopy a)

variable (J) in
theorem eventually_relabelsOn : ∀ᶠ g in relabelFilter e, RelabelsOn e J g :=
  (eventually_ge_atTop J).mono fun D le => (exists_relabelsOn e D).choose_spec.imp fun _ =>
    .imp_right fun h n hn => h n (le hn)

section

variable {α β : Type} {X : SampleSpace → α} {Y : SampleSpace → β}

theorem RelabelsOn.smul_eq {e g} (hg : RelabelsOn e D g) (hX : DependsOn X D) :
    g • X = X ∘ relabel e :=
  have ⟨_, moved, copied⟩ := hg
  funext fun ω => hX fun n hn => (moved ω n).trans (symbol_congr ω (copied n hn))

theorem IsLocal.eventually_smul_eq (hX : IsLocal X) :
    ∀ᶠ g in copyFilter a, g • X = X ∘ restrictCopy a :=
  hX.elim fun J hJ => (eventually_relabelsOn _ J).mono fun _ hg => hg.smul_eq hJ

theorem Uniform.comp_restrictCopy (hX : Uniform X) : Uniform (X ∘ restrictCopy a) :=
  (hX.isLocal.eventually_smul_eq a).exists.elim fun g eq => eq ▸ hX.smul g

theorem IsLocal.independent_comp_restrictCopy (hX : IsLocal X) (hY : IsLocal Y) :
    Independent (X ∘ restrictCopy 0) (Y ∘ restrictCopy 1) :=
  have ⟨⟨_, hX⟩, _, hY⟩ := And.intro hX hY
  independent_of_dependsOn_of_disjoint
    (fun _ _ agree => hX fun _ hn => agree _ (mem_map_of_mem _ hn))
    (fun _ _ agree => hY fun _ hn => agree _ (mem_map_of_mem _ hn)) disjoint_map_siteCopy

theorem Independent.exists_smul_eq_comp_restrictCopy (h : Independent X Y) :
    ∃ g : LocalPerm, g • X = X ∘ restrictCopy 0 ∧ g • Y = Y ∘ restrictCopy 1 := by
  obtain ⟨_, _, E, E', both, left, right⟩ := h
  obtain ⟨g, eq⟩ := both.exists_smul_eq (uniform_pair_iff.2 ⟨both.fst.comp_restrictCopy 0,
    both.snd.comp_restrictCopy 1, both.fst.isLocal.independent_comp_restrictCopy both.snd.isLocal⟩)
  exact ⟨g, funext fun ω => left congr(($eq ω).1), funext fun ω => right congr(($eq ω).2)⟩

end

variable (c : Fin 2 → ℝ≥0)

def rotateCoeffs : Module.End ℝ (Site →₀ ℝ) := ∑ a, c a • Finsupp.lmapDomain ℝ ℝ (siteCopy a)

theorem rotateCoeffs_eq (ξ) : rotateCoeffs c ξ = ∑ a, (c a • ξ).embDomain (siteCopy a) := by
  simp [rotateCoeffs, Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_smul]

theorem rotateCoeffs_apply (ξ n) : rotateCoeffs c ξ (siteCopy a n) = (c a • ξ) n := by
  fin_cases a <;>
    simp [rotateCoeffs_eq, Finsupp.embDomain_of_notMem_range, siteCopy_inj, -Prod.exists]

variable {c} in
theorem siteVariance_rotateCoeffs (unit : c 0 ^ 2 + c 1 ^ 2 = 1) (ξ) :
    siteVariance (rotateCoeffs c ξ) = siteVariance ξ :=
  calc _ = siteVariance (c 0 • ξ) + siteVariance (c 1 • ξ) := by
        rw [rotateCoeffs_eq, Fin.sum_univ_two, siteVariance,
          Finsupp.sum_add_index_of_disjoint disjoint_map_siteCopy]
        exact congrArg₂ _ Finsupp.sum_embDomain Finsupp.sum_embDomain
    _ = _ := by simp [NNReal.smul_def, ← add_mul, ← NNReal.coe_pow, ← NNReal.coe_add, unit]

namespace PartitionProfile

theorem ofCoeffs_rotateCoeffs (ξ t) :
    ofCoeffs (rotateCoeffs c ξ) t = ⨅ a, ((c a • ofCoeffs ξ) t).comap (restrictCopy a) := by
  simp only [← ofCoeffs_smul]
  ext ω ω'
  rw [ofCoeffs_iff, forall_site, Setoid.iInf_iff]
  simp only [rotateCoeffs_apply]
  exact forall_congr' fun _ => ofCoeffs_iff.symm

def rotate (x : PartitionProfile) : PartitionProfile where
  partitionAt t := ⨅ a, ((c a • x) t).comap (restrictCopy a)
  exists_coeffs := by
    obtain ⟨g, ξ, rfl⟩ := x.exists_eq
    obtain ⟨k, moved⟩ := exists_smul_iInf_comap fun _ => g
    have known (t) : k • ofCoeffs (rotateCoeffs c ξ) t =
        ⨅ a, ((c a • g • ofCoeffs ξ) t).comap (restrictCopy a) := by
      simp only [ofCoeffs_rotateCoeffs, moved, ← localPerm_nnreal_smul_comm, smul_apply]
    exact ⟨k, rotateCoeffs c ξ, (funext known).symm⟩

variable {x : PartitionProfile}

theorem rotate_iff {t ω ω'} :
    rotate c x t ω ω' ↔ ∀ a, (c a • x) t (restrictCopy a ω) (restrictCopy a ω') := Setoid.iInf_iff

theorem rotate_ofCoeffs (ξ) : rotate c (ofCoeffs ξ) = ofCoeffs (rotateCoeffs c ξ) :=
  PartitionProfile.ext (funext (ofCoeffs_rotateCoeffs c ξ)).symm

theorem nnreal_smul_rotate (t : ℝ≥0) (x) : t • rotate c x = rotate c (t • x) :=
  PartitionProfile.ext (funext fun _ => by
    simp only [rotate, smul_comm _ t, nnreal_smul_apply t, Setoid.comap_iInf,
      iInf_comm (ι := Fin 2)])

@[simp] theorem rotate_zero : rotate c 0 = 0 := by simpa using (nnreal_smul_rotate c 0 0).symm

theorem single_sq_add : (Pi.single a 1 : Fin 2 → ℝ≥0) 0 ^ 2 +
    (Pi.single a 1 : Fin 2 → ℝ≥0) 1 ^ 2 = 1 := by
  fin_cases a <;> simp

theorem exists_smul_rotate_of_eq (g : Fin 2 → LocalPerm) : ∃ k : LocalPerm, ∀ c g' x,
    (∀ a, c a ≠ 0 → g a = g') → k • rotate c x = rotate c (g' • x) := by
  obtain ⟨k, moved⟩ := exists_smul_iInf_comap g
  refine ⟨k, fun c g' x eq => PartitionProfile.ext (funext fun t => ?_)⟩
  have member (a) : c a • g' • x = g a • c a • x := by
    by_cases zero : c a = 0
    · simp [zero, PartitionProfile.smul_zero]
    · rw [eq a zero, localPerm_nnreal_smul_comm]
  simp only [rotate, smul_apply, moved, member]

theorem exists_smul_rotate (g : LocalPerm) :
    ∃ k : LocalPerm, ∀ c x, k • rotate c x = rotate c (g • x) :=
  (exists_smul_rotate_of_eq fun _ => g).imp fun _ hk c x => hk c g x fun _ _ => rfl

theorem smul_ofCoeffs_iff {k ξ t ω ω'} (hk : k ∈ localPermsOn D) (inside : ξ.support ⊆ D) :
    (k • ofCoeffs ξ) t ω ω' ↔ (∀ n : D, t ≤ ξ n → (k • pattern D) ω n = (k • pattern D) ω' n) ∧
      (t ≤ 0 → ∀ n ∉ D, ω n = ω' n) := by
  let Same (n) := t ≤ ξ n → k.1.symm ω n = k.1.symm ω' n
  have outside (n) (hn : n ∉ D) : Same n ↔ (t ≤ 0 → ω n = ω' n) := by
    have fixed (u) : k.1.symm u n = u n := (inv_mem hk).apply_of_notMem u n hn
    simp only [Same, fixed, Finsupp.notMem_support_iff.1 (mt (inside ·) hn)]
  calc (k • ofCoeffs ξ) t ω ω' ↔ ∀ n, Same n := ofCoeffs_iff
    _ ↔ (∀ n : D, Same n) ∧ ∀ n ∉ D, Same n := by
        simp only [Subtype.forall, ← forall_and, ← or_imp, em, true_imp_iff]
    _ ↔ (∀ n : D, Same n) ∧ (t ≤ 0 → ∀ n ∉ D, ω n = ω' n) := by
        simp +contextual only [outside, not_false_iff, forall_comm (α := t ≤ 0)]

theorem eventually_smul_eq_of_relabel {y : PartitionProfile} (known : ∀ t ω ω', y t ω ω' ↔
      x t (relabel e ω) (relabel e ω') ∧ (t ≤ 0 → ∀ n ∉ Set.range (relabelSite e), ω n = ω' n)) :
    ∀ᶠ g in relabelFilter e, g • x = y := by
  obtain ⟨D, k, hk, ξ, inside, rfl⟩ := x.eventually_exists_eq.exists
  filter_upwards [eventually_relabelsOn e D] with g hg
  refine PartitionProfile.ext (funext fun t => Setoid.ext fun ω ω' => ?_)
  let W := k • pattern D
  have same_word (u) : W (g.1.symm u) = W (relabel e u) :=
    congrFun (hg.smul_eq (dependsOn_smul hk (dependsOn_pattern D))) u
  obtain ⟨σ, moved, copied⟩ := hg
  let π := Equiv.prodCongrRight σ
  have rest : π '' Dᶜ = relabelSite e '' Dᶜ ∪ (Set.range (relabelSite e))ᶜ := by
    rw [Set.image_compl_eq π.bijective, ← (relabelSite e).injective.compl_image_eq]
    exact congrArg _ (Set.image_congr fun n hn => Prod.ext rfl (copied n hn))
  let Inside := ∀ n : D, t ≤ ξ n → W (relabel e ω) n = W (relabel e ω') n
  let Agree (S : Set Site) := t ≤ 0 → ∀ n ∈ S, ω n = ω' n
  calc (g • k • ofCoeffs ξ) t ω ω' ↔ Inside ∧ Agree (π '' Dᶜ) := by
        simpa only [Inside, Agree, ← same_word, moved, Set.forall_mem_image] using!
          smul_ofCoeffs_iff (ω := g.1.symm ω) (ω' := g.1.symm ω') hk inside
    _ ↔ (Inside ∧ Agree (relabelSite e '' Dᶜ)) ∧ Agree (Set.range (relabelSite e))ᶜ := by
        simp only [rest, Agree, Set.forall_mem_union, imp_and, and_assoc]
    _ ↔ y t ω ω' := by
        rw [known, smul_ofCoeffs_iff hk inside]
        simp only [Agree, Set.forall_mem_image]
        rfl

theorem eventually_smul_eq_copy (x : PartitionProfile) :
    ∀ᶠ g in copyFilter a, g • x = x.rotate (Pi.single a 1) := by
  refine eventually_smul_eq_of_relabel _ fun t ω ω' => ?_
  have other_sites : (∀ n ∉ Set.range (siteCopy a), ω n = ω' n) ↔
      ∀ b ≠ a, restrictCopy b ω = restrictCopy b ω' := by
    have mem (b m) : siteCopy b m ∈ Set.range (siteCopy a) ↔ b = a := by
      simp [siteCopy_inj, eq_comm, -Prod.exists]
    rw [forall_site]
    simp only [mem, funext_iff]
    exact forall_congr' fun b => forall_comm
  let Same (b) (y : PartitionProfile) := y t (restrictCopy b ω) (restrictCopy b ω')
  calc _ ↔ ∀ b, Same b ((Pi.single a 1 : _ → ℝ≥0) b • x) := rotate_iff _
    _ ↔ Same a x ∧ ∀ b ≠ a, Same b 0 := by
        rw [← and_forall_ne a]
        simp +contextual
    _ ↔ Same a x ∧ ∀ b ≠ a, t ≤ 0 → restrictCopy b ω = restrictCopy b ω' := by
        simp only [Same, zero_iff]
    _ ↔ Same a x ∧ (t ≤ 0 → ∀ n ∉ Set.range (siteCopy a), ω n = ω' n) := by
        simp only [other_sites, forall_comm (α := t ≤ 0)]

theorem exists_eventually_smul_rotate_rotate : ∃ e, ∀ c d x,
    ∀ᶠ g in relabelFilter e, g • rotate c (rotate d x) = rotate d (rotate c x) := by
  let swap (l : ℕ) := l / 4 * 4 + l % 2 * 2 + l / 2 % 2
  let e := Involutive.toPerm swap fun _ => by grind
  have copies (a b ω) :
      restrictCopy b (restrictCopy a (relabel e ω)) = restrictCopy a (restrictCopy b ω) :=
    funext fun n => symbol_congr ω (show swap (2 * (2 * _ + b) + a) = 2 * (2 * _ + a) + b by grind)
  have onto : Surjective (relabelSite e) := surjective_id.prodMap e.surjective
  refine ⟨e, fun c d x => eventually_smul_eq_of_relabel e fun t ω ω' => ?_⟩
  let Same (r : ℝ≥0) (u u') := (r • x) t u u'
  have quarters (c d u u') : rotate c (rotate d x) t u u' ↔ ∀ a b,
      Same (d b * c a) (restrictCopy b (restrictCopy a u)) (restrictCopy b (restrictCopy a u')) :=
    (rotate_iff c).trans <| forall_congr' fun a => by
      rw [nnreal_smul_rotate, rotate_iff]
      exact forall_congr' fun b => by rw [smul_smul]
  simp [quarters, copies, onto.range_eq, and_and_and_comm, mul_comm]

def Symmetry : Type := Submonoid.closure (M := Function.End PartitionProfile)
  (.range (MulAction.toEndHom (M := LocalPerm)) ∪ rotate '' {c | c 0 ^ 2 + c 1 ^ 2 = 1})
deriving Monoid

instance : MulAction Symmetry PartitionProfile := Submonoid.mulAction _

def Symmetry.ofLocalPerm : LocalPerm →* Symmetry :=
  MulAction.toEndHom.codRestrict _ fun g => Submonoid.subset_closure (.inl ⟨g, rfl⟩)

def Symmetry.rotation {c : Fin 2 → ℝ≥0} (unit : c 0 ^ 2 + c 1 ^ 2 = 1) : Symmetry :=
  ⟨rotate c, Submonoid.subset_closure (.inr ⟨c, unit, rfl⟩)⟩

abbrev Symmetry.copy : Symmetry := .rotation (single_sq_add a)

@[elab_as_elim] theorem Symmetry.induction_on {P : Symmetry → Prop} (φ)
    (renamed : ∀ g, P (ofLocalPerm g))
    (rotated : ∀ c unit, P (rotation (c := c) unit))
    (mul : ∀ φ φ', P φ → P φ' → P (φ * φ')) : P φ := by
  refine Submonoid.closure_induction (motive := fun φ mem => P ⟨φ, mem⟩) ?_ (renamed 1)
    (fun _ _ _ _ => mul _ _) φ.2
  rintro _ (⟨g, rfl⟩ | ⟨c, unit, rfl⟩)
  exacts [renamed g, rotated c unit]

instance : SMulCommClass Symmetry ℝ≥0 PartitionProfile where
  smul_comm φ t :=
    φ.induction_on (localPerm_nnreal_smul_comm · t) (fun c _ x => (nnreal_smul_rotate c t x).symm)
    fun _ _ left right x => by rw [mul_smul, right, left, mul_smul]

end PartitionProfile

end Discrete
