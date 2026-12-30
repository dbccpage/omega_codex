import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.CompactInduction
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Integration
import Gln.ArtinConjecture.AllFields.Chains.Orbits
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Pointwise
open Function Filter Topology Set
namespace ArtinAllFields.Cx.FlagStrata
open Ch Sys Lc Ind
variable {R G P Q Y Y' Γ I : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [SigmaCompactSpace P] {H : Subgroup G} [IsClosed (H : Set G)] {χ : H →* Rˣ}
  {f : G → R} {U : ℕ → Subgroup G} {Z₀ Z C W : Set (G ⧸ H)}

theorem exists_over [TopologicalSpace Y] [TopologicalSpace Y'] [WeaklyLocallyCompactSpace Y] {θ : Y → Y'} (o : ∀ y, 𝓝[range θ] θ y ≤ .map θ (𝓝 y))
    {C} (c : IsCompact C) (le : C ⊆ range θ) : ∃ D, IsCompact D ∧ C ⊆ θ '' D := by
  refine c.induction_on ⟨∅, by simp⟩ (fun _ _ h ⟨D, c, k⟩ => ⟨D, c, h.trans k⟩)
    (fun _ _ ⟨_, c, h⟩ ⟨_, d, k⟩ => ⟨_, c.union d, by rw [image_union]; exact union_subset_union h k⟩) fun x m => ?_
  obtain ⟨y, rfl⟩ := le m
  obtain ⟨D, c, n⟩ := exists_compact_mem_nhds y
  exact ⟨_, nhdsWithin_mono _ le (o y (image_mem_map n)), D, c, le_rfl⟩

theorem open_orbit (ν : P →* G) (c : Continuous ν) (a : G) (l : IsLocallyClosed (range fun x => (↑(a * ν x) : G ⧸ H))) (y) :
    𝓝[range fun x => ↑(a * ν x)] (↑(a * ν y) : G ⧸ H) ≤ .map (fun x => ↑(a * ν x)) (𝓝 y) := by
  let O := range fun x => (↑(a * ν x) : G ⧸ H)
  have : LocallyCompactSpace O := l.locallyCompactSpace
  let : MulAction P O :=
    { smul x o := ⟨(a * ν x * a⁻¹) • o.1, by obtain ⟨_, y, rfl⟩ := o; exact ⟨x * y, by simp [mul_assoc]⟩⟩
      one_smul o := Subtype.ext (show (a * ν 1 * a⁻¹) • o.1 = _ by simp)
      mul_smul x y o := Subtype.ext (show (a * ν (x * y) * a⁻¹) • o.1 = (a * ν x * a⁻¹) • (a * ν y * a⁻¹) • o.1 by simp [mul_smul]) }
  have e (x y : P) : x • (⟨_, y, rfl⟩ : O) = ⟨_, x * y, rfl⟩ := Subtype.ext (show (a * ν x * a⁻¹) • (↑(a * ν y) : G ⧸ H) = _ by simp [mul_assoc])
  have : ContinuousSMul P O := ⟨(((c.fst'.const_mul a).mul_const a⁻¹).smul continuous_subtype_val.snd').subtype_mk _⟩
  have : MulAction.IsPretransitive P O := ⟨by rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩; exact ⟨y * x⁻¹, by rw [e, inv_mul_cancel_right]⟩⟩
  have := Filter.map_mono (m := Subtype.val) ((isOpenMap_smul_of_sigmaCompact (G := P) (⟨_, 1, rfl⟩ : O)).nhds_le y)
  simp only [e, mul_one, map_nhds_subtype_val] at this
  exact this

theorem exists_between (t : Tower U) (c : IsCompact C) (o : IsOpen Z) (le : C ⊆ Z) : ∃ W, IsCompact W ∧ IsOpen W ∧ C ⊆ W ∧ W ⊆ Z := by
  refine c.induction_on ⟨∅, by simp⟩ (fun _ _ h ⟨W, c, o, k, l⟩ => ⟨W, c, o, h.trans k, l⟩)
    (fun _ _ ⟨_, a, b, c, d⟩ ⟨_, a', b', c', d'⟩ => ⟨_, a.union a', b.union b', union_subset_union c c', union_subset d d'⟩) fun x m => ?_
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  have c : Continuous fun u => (↑(u * a) : G ⧸ H) := QuotientGroup.continuous_mk.comp (continuous_mul_const a)
  obtain ⟨n, h⟩ := t.small _ ((o.preimage c).mem_nhds (by simpa using le m))
  have o := ((QuotientGroup.isOpenMap_coe (N := H)).comp (isOpenMap_mul_right a)) _ (t.isOpen n)
  exact ⟨_, nhdsWithin_le_nhds (o.mem_nhds ⟨1, by simp⟩), _, (t.isCompact n).image c, o, le_rfl, image_subset_iff.2 h⟩

theorem exists_supp (i : IsInd χ f) : ∃ C : Set (G ⧸ H), IsCompact C ∧ ∀ a : G, ↑a ∈ C ↔ f a ≠ 0 := by
  obtain ⟨C, c, h⟩ := i.cpt
  refine ⟨_, (c.inter_right (i.lc.isOpen_fiber 0).isClosed_compl).image QuotientGroup.continuous_mk, fun a => ⟨fun ⟨b, m, e⟩ z => m.2 ?_, fun n => ?_⟩⟩
  · simpa [z] using i.eqv a ⟨_, QuotientGroup.eq.1 e.symm⟩
  · obtain ⟨h, m⟩ := h a n
    exact ⟨_, ⟨m, by simpa [i.eqv, Units.smul_def]⟩, by simp⟩

variable (W) in
def cut : Module.End R (G → R) := .pi fun a => if ↑a ∈ W then .proj a else 0
@[simp] theorem cut_apply (a) : cut W f a = if ↑a ∈ W then f a else 0 := by split_ifs <;> simp [cut, *]

theorem ind_cut (e : ∀ a (h : H), f (a * h) = χ h • f a) (lc : IsLocallyConstant f) (c : IsCompact W) (o : IsOpen W) : IsInd χ (cut W f) := by
  obtain ⟨D, d, le⟩ := exists_over (fun y => nhdsWithin_le_nhds.trans (QuotientGroup.isOpenMap_coe.nhds_le y)) c fun x _ => QuotientGroup.mk_surjective x
  refine ⟨by simp [e], ?_, D, d, fun a n => ?_⟩
  · rw [funext cut_apply]; exact (LocallyConstant.indicator ⟨f, lc⟩ (IsClopen.preimage ⟨c.isClosed, o⟩ QuotientGroup.continuous_mk)).2
  · obtain ⟨b, m, e⟩ := le (show ↑a ∈ W from by_contra fun h => n (by simp [h]))
    exact ⟨⟨_, QuotientGroup.eq.1 e.symm⟩, by simpa⟩

variable {𝒮 : Submodule R (G → R)}

variable (𝒮 Z₀ Z) in
def secs : Submodule R (G → R) := (𝒮 ⊓ vanish R R (QuotientGroup.mk ⁻¹' Z₀)).map (cut Z)

variable (U χ 𝒮 Z₀ Z) in
structure Frame : Prop where
  tower : Tower U
  lc : IsLocallyConstant χ
  mem : ∀ f, f ∈ 𝒮 ↔ IsInd χ f
  cl₀ : IsClosed Z₀
  cl : IsClosed Z

variable [Group Γ] [MulAction Γ I] (ι : Γ →* G)

variable (I 𝒮) in
def cs : Sys R Γ I (G → R) := ⟨(· • ·), fun γ f a => f ((ι γ)⁻¹ * a), fun _ => 𝒮, fun _ => ⊥⟩

variable (Z) in
def Stable : Prop := ∀ γ (a : G), ↑((ι γ)⁻¹ * a) ∈ Z ↔ ↑a ∈ Z

namespace Frame
variable (F : Frame χ U Z₀ Z 𝒮) {ι}
include F

theorem eqv (m : f ∈ secs Z₀ Z 𝒮) (a) (h : H) : f (a * h) = χ h • f a := by obtain ⟨g, m, rfl⟩ := m; simp [((F.mem g).1 m.1).eqv]

theorem supp (m : f ∈ secs Z₀ Z 𝒮) : ∃ C ⊆ Z \ Z₀, IsCompact C ∧ ∀ a : G, ↑a ∈ C ↔ f a ≠ 0 := by
  obtain ⟨g, m, rfl⟩ := m
  obtain ⟨C, c, h⟩ := exists_supp ((F.mem g).1 m.1)
  exact ⟨Z ∩ C, QuotientGroup.forall_mk.2 fun a k => ⟨k.1, fun z => (h a).1 k.2 (m.2 a z)⟩, c.inter_left F.cl, by simp [h]⟩

theorem valid (free : ∀ (γ : Γ) (i : I), γ • i = i → γ = 1) (s₀ : Stable Z₀ ι) (s : Stable Z ι) : (cs I (secs Z₀ Z 𝒮) ι).Valid := by
  refine ⟨one_smul _, mul_smul, free, fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, by simp [cs], by simp [cs, mul_assoc], fun _ _ _ _ => le_rfl,
    fun _ _ _ _ => le_rfl, ?_, fun _ _ f (m : f = 0) => m ▸ rfl⟩
  rintro γ _ _ ⟨g, m, rfl⟩
  obtain ⟨e, lc, C, c, h⟩ := (F.mem g).1 m.1
  exact ⟨fun a => g ((ι γ)⁻¹ * a), ⟨(F.mem _).2 ⟨by simp only [← mul_assoc, e, implies_true], lc.comp_continuous (continuous_const_mul _), _,
    c.image (continuous_const_mul (ι γ)), fun a n => (h _ n).imp fun _ m => ⟨_, m, by simp [mul_assoc]⟩⟩, fun a k => m.2 _ ((s₀ γ a).2 k)⟩,
    funext fun a => by simp only [cs, cut_apply, s γ a]⟩

variable {ρ : G ⧸ H → G ⧸ H}

theorem cut_mem (cρ : ContinuousOn ρ (Z \ Z₀)) (w : IsClopen W) (m : f ∈ secs Z₀ Z 𝒮) : cut (ρ ⁻¹' W) f ∈ secs Z₀ Z 𝒮 := by
  obtain ⟨C, le, c, h⟩ := F.supp m
  obtain ⟨g, m, rfl⟩ := m
  have cl {W} := (cρ.mono le).preimage_isClosed_of_isClosed (t := W) c.isClosed
  obtain ⟨V, c, o, l, k⟩ := exists_between F.tower (c.of_isClosed_subset (cl w.1) inter_subset_left) (cl w.compl.1).isOpen_compl fun _ a b => b.2 a.2
  have i := (F.mem g).1 m.1
  refine ⟨_, ⟨(F.mem _).2 (ind_cut i.eqv i.lc c o), fun a z => by simp [show g a = 0 from m.2 a z]⟩, funext fun a => ?_⟩
  have := And.intro (h a) (And.intro (@l a) (@k a))
  simp only [cut_apply, mem_preimage, mem_inter_iff, mem_compl_iff] at this ⊢
  clear * - this; grind

theorem bounds (v : (cs I (secs Z₀ Z 𝒮) ι).Valid) (cρ : ContinuousOn ρ (Z \ Z₀)) (inv : ∀ γ (a : G), ↑a ∈ Z \ Z₀ → ρ ↑(ι γ * a) = ρ a)
    (x : (cs I (secs Z₀ Z 𝒮) ι).Ch) (h : ∀ o ∈ Z \ Z₀, ∃ y, x - d y ∈
      Submodule.span R {x | ∃ s, ∃ f ∈ secs Z₀ Z 𝒮, (∀ a : G, ↑a ∈ Z \ Z₀ → ρ a = ρ o → f a = 0) ∧ of _ s f = x}) : ∃ y, d y = x := by
  have (W : Set (G ⧸ H)) (w : IsClopen W) : ∃ E : Module.End R (cs I (secs Z₀ Z 𝒮) ι).Ch, (∀ x, d (E x) = E (d x)) ∧
      ∀ s, ∀ f ∈ secs Z₀ Z 𝒮, E (of _ s f) = of _ s (cut (ρ ⁻¹' Wᶜ) f) := by
    have m : (cs I (secs Z₀ Z 𝒮) ι).IsMap (cs I (secs Z₀ Z 𝒮) ι) id id (cut (ρ ⁻¹' Wᶜ)) := by
      refine ⟨fun _ _ => rfl, fun _ _ => .of_comb (by simp), fun γ _ _ f m => funext fun a => ?_, fun _ _ _ => F.cut_mem cρ w.compl, by simp +contextual [cs]⟩
      obtain ⟨C, le, -, h⟩ := F.supp m
      by_cases z : f ((ι γ)⁻¹ * a) = 0
      · simp [cs, z]
      · simp [cs, ← inv γ _ (le ((h _).2 z))]
    exact ⟨_, (m.isHom v v).comm, fun s f k => by rw [m.map_of k, List.map_id]⟩
  choose! E Ed Eo using this
  obtain ⟨C, le, c, z⟩ : ∃ C ⊆ Z \ Z₀, IsCompact C ∧ ∀ W, IsClopen W → MapsTo ρ C W → E W x = 0 := by
    refine Sys.Ch.ind (fun s f m => ?_) (fun x y ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ => ⟨_, union_subset a a', b.union b', fun W w l => ?_⟩) x
    · obtain ⟨C, le, c, h⟩ := F.supp m
      refine ⟨C, le, c, fun W w l => ?_⟩
      rw [Eo W w s f m, show cut (ρ ⁻¹' Wᶜ) f = 0 from funext fun a => by simpa [h] using mt (@l a), of_zero]
    · rw [mapsTo_union] at l; rw [map_add, c W w l.1, c' W w l.2, add_zero]
  suffices ∃ W, IsClopen W ∧ MapsTo ρ C W ∧ ∃ y, d y = x - E W x by obtain ⟨W, w, l, h⟩ := this; rwa [z W w l, sub_zero] at h
  refine c.induction_on ⟨∅, isClopen_empty, by simp, 0, ?_⟩ (fun _ _ h ⟨W, w, l, e⟩ => ⟨W, w, l.mono_left h, e⟩)
    (fun _ _ ⟨V, u, l, y, e⟩ ⟨W, w, k, y', e'⟩ => ⟨_, u.union w, l.union_union k, y + E V y', ?_⟩) fun o m => ?_
  · simp [show E ∅ = 1 from hom_ext fun s _ f m => (Eo _ isClopen_empty s f m).trans (congrArg (of _ s) (by ext; simp))]
  · have : E (V ∪ W) = E V * E W := hom_ext fun s _ f m => by
      rw [Module.End.mul_apply, Eo _ (u.union w) s f m, Eo W w s f m, Eo V u s _ (F.cut_mem cρ w.compl m)]
      exact congrArg _ (funext fun a => by by_cases h : ρ a ∈ V <;> simp [h])
    simp [this, Ed V u, e, e']
  obtain ⟨y, h⟩ := h o (le m)
  have : ∀ᶠ W in (𝓝 (ρ o)).smallSets, IsClopen W → E W (x - d y) = x - d y := by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ a b => (a.and b).mono fun W h w => by rw [map_add, h.1 w, h.2 w])
      (fun _ _ _ a => a.mono fun W h w => by rw [map_smul, h w]) h
    rintro _ ⟨s, f, m, z, rfl⟩
    obtain ⟨C, le, c, h⟩ := F.supp m
    refine eventually_smallSets.2 ⟨_, (c.image_of_continuousOn (cρ.mono le)).isClosed.compl_mem_nhds ?_, fun W l w => (Eo W w s f m).trans (congrArg _ (funext fun a => ?_))⟩
    · rintro ⟨⟨a⟩, m, e⟩; exact (h a).1 m (z a (le m) e)
    · rw [cut_apply, ite_eq_left_iff, not_imp_comm]; exact fun n k => l k ⟨_, (h a).2 (Ne.symm n), rfl⟩
  obtain ⟨V, ⟨k, op⟩, e⟩ := (nhds_basis_opens _).smallSets.eventually_iff.1 this
  obtain ⟨W, c, op, k, l⟩ := exists_between F.tower isCompact_singleton op (singleton_subset_iff.2 k)
  refine ⟨_, cρ.mono le o m (op.mem_nhds (k rfl)), W, ⟨c.isClosed, op⟩, fun _ => id, y - E W y, ?_⟩
  have := e l ⟨c.isClosed, op⟩
  simp only [map_sub, Ed W ⟨c.isClosed, op⟩] at this ⊢
  linear_combination (norm := abel) this

theorem restrict [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [SigmaCompactSpace Q] [LocallyCompactSpace Q] (ν : AddChar Q G)
    (c : Continuous ν) (cpt : IsCompact {q | ν q ∈ H}) (triv : ∀ q h, χ ⟨ν q, h⟩ = 1) (a : G) (cl : IsClosed C)
    (e : (range fun q => ↑(a * ν q)) = C ∩ (Z \ Z₀)) (φ : Q → R) :
    (∃ f ∈ secs Z₀ Z 𝒮, (fun q => f (a * ν q)) = φ) ↔ IsSch univ φ ∧ ∀ q l, ν l ∈ H → φ (q + l) = φ q := by
  let θ (q : Q) : G ⧸ H := ↑(a * ν q)
  have l : IsLocallyClosed (range θ) := e ▸ cl.isLocallyClosed.inter (F.cl.isLocallyClosed.inter F.cl₀.isOpen_compl.isLocallyClosed)
  have o : ∀ q, 𝓝[range θ] θ q ≤ .map θ (𝓝 q) :=
    have : SigmaCompactSpace (Multiplicative Q) := ‹SigmaCompactSpace Q›
    open_orbit ν.toMonoidHom c a l
  have eq {x y} (h : θ x = θ y) : ∃ l, ν l ∈ H ∧ x + l = y :=
    ⟨-x + y, by simpa [ν.map_add_eq_mul, ν.map_neg_eq_inv, mul_assoc] using QuotientGroup.eq.1 h, by simp⟩
  have inv {f : G → R} (k : ∀ a (h : H), f (a * h) = χ h • f a) (q l) (m : ν l ∈ H) : f (a * ν (q + l)) = f (a * ν q) := by
    rw [ν.map_add_eq_mul, ← mul_assoc, k _ ⟨_, m⟩, triv, one_smul]
  constructor
  · rintro ⟨f, m, rfl⟩
    obtain ⟨K, le, k, h⟩ := F.supp m
    obtain ⟨D, d, le⟩ := exists_over o (k.inter_left cl) ((inter_subset_inter_right _ le).trans e.ge)
    refine ⟨⟨?_, .of_support_subset_isCompact (d.add cpt) fun q n => ?_, subset_univ _⟩, inv (F.eqv m)⟩
    · obtain ⟨g, m, rfl⟩ := m
      convert ((F.mem g).1 m.1).lc.comp_continuous (c.const_mul a) with q
      exact (cut_apply _).trans (if_pos (e.le ⟨q, rfl⟩).2.1)
    · obtain ⟨x, m, h⟩ := le ⟨(e.le ⟨q, rfl⟩).1, (h _).2 n⟩
      exact ⟨x, m, eq h⟩
  rintro ⟨s, i⟩
  obtain ⟨u, lc, hu, -⟩ := (F.tower.exists_sec (H := H) ‹_›).choose_spec.exists_unit F.lc
  replace hu (a) (h : H) : (u (a * h)).1 = χ h • (u a).1 := congrArg Units.val (hu a h)
  obtain ⟨ψ, s, i, hψ⟩ : ∃ ψ : Q → R, IsSch univ ψ ∧ (∀ q l, ν l ∈ H → ψ (q + l) = ψ q) ∧ ∀ q, φ q = ψ q * u (a * ν q) :=
    ⟨_, s.smul ((lc.comp_continuous (c.const_mul a)).comp (·⁻¹.1)), fun q l m => by simp [i q l m, Units.ext (inv (f := (u ·|>.1)) hu q l m)], fun q => by rw [mul_comm]; simp⟩
  have (r : R) : ∃ f ∈ secs Z₀ Z 𝒮, ∀ q, f (a * ν q) = if ψ q = r then r * u (a * ν q) else 0 := by
    obtain rfl | n := eq_or_ne r 0; exact ⟨0, by simp⟩
    obtain ⟨W, c, o, l, k⟩ := exists_between F.tower ((s.fibre n).compact.image (f := θ) (QuotientGroup.continuous_mk.comp (c.const_mul a)))
      ((isOpen_interior (s := {x | x ∈ range θ → x ∈ θ '' (ψ ⁻¹' {r})})).sdiff F.cl₀) <| image_subset_iff.2 fun q m =>
        ⟨mem_interior_iff_mem_nhds.2 (mem_inf_principal.1 (o q (image_mem_map ((s.fibre n).isOpen.mem_nhds m)))), (e.le ⟨q, rfl⟩).2.2⟩
    refine ⟨_, Submodule.smul_mem _ r (Submodule.mem_map_of_mem ⟨(F.mem _).2 (ind_cut hu (lc.comp Units.val) c o),
      fun b m => (cut_apply b).trans (if_neg fun h => (k h).2 m)⟩), fun q => ?_⟩
    have : ↑(a * ν q) ∈ W ↔ ψ q = r := ⟨fun h => by
      obtain ⟨x, m, h⟩ := interior_subset (k h).1 ⟨q, rfl⟩
      obtain ⟨l, hl, rfl⟩ := eq h
      exact (i x l hl).trans m, fun h => l ⟨q, h, rfl⟩⟩
    simp [this, (e.le ⟨q, rfl⟩).2.1]
  choose f m h using this
  exact ⟨∑ r ∈ s.finite.toFinset, f r, sum_mem fun r _ => m r, funext fun q => by simp [h, hψ]⟩

end ArtinAllFields.Cx.FlagStrata.Frame
