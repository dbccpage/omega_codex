import Gln.ArtinConjecture.AllFields.BaseChange.Towers.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SelmerDeterminant
import Gln.ArtinConjecture.AllFields.BaseChange.Units.CharactersAndRanks
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {V : F.Lev} {𝔭 : Ideal S.Λ} {w : Place p} {N : ℕ}

namespace AuxiliaryPrimeTowers
scoped instance instIsCNLPadicInt_artinConjecture : CA.IsCNL ℤ_[p] := {}
variable {R R' : Type} [CommRing R] [CommRing R'] [CharP R p] [CharP R' p] {f f' : F.G → ℤ_[p]} (x : S.Λ →+* R)

def dv (f : F.G → ℤ_[p]) (μ : S.Λ) : R := S.int (Pt.taylor x μ) f
abbrev up (η : F.G → ZMod p) (g : F.G) : ℤ_[p] := (η g).val
@[simp] theorem bar_up (η : F.G → ZMod p) : bar (up η) = η := funext fun g => by rw [bar, map_natCast, ZMod.natCast_zmod_val]
variable (R) in
def fp : ZMod p →+* R := ZMod.castHom dvd_rfl R
theorem eq_fp (φ : ℤ_[p] →+* R) (a) : φ a = fp R (PadicInt.toZMod a) :=
  RingHom.congr_fun ((padicIntHom_unique φ).trans (padicIntHom_unique ((fp R).comp PadicInt.toZMod)).symm) a
theorem eq_of_dvd {a b : R} (h : (p : R) ∣ a - b) : a = b := by simpa [sub_eq_zero] using h

variable (S) in
structure IsDir (f : F.G → ℤ_[p]) : Prop where
  fn : S.IsFn f
  mem : bar f ∈ S.homs (ZMod p)
theorem dir_hom (h : f ∈ S.homs ℤ_[p]) : IsDir S f := ⟨Lev.isFn_of_mem h, fun a b => by simp [bar, h.1], fun g k => by simp [bar, h.2 g k]⟩
theorem dir_up {η} (h : η ∈ S.homs (ZMod p)) : IsDir S (up η) := ⟨Lev.isFn_val h, by rwa [bar_up]⟩
theorem dir_dε : IsDir S F.dε := ⟨Lev.isFn_dε, S.σ_mem⟩
theorem IsDir.mono (h : IsDir S f) (le : S ≤ T) : IsDir T f := ⟨h.fn.mono le, S.homs_mono le h.mem⟩
theorem IsDir.eq (h : IsDir S f) (a b) : PadicInt.toZMod (f (a * b)) = PadicInt.toZMod (f a) + PadicInt.toZMod (f b) := h.mem.1 a b

theorem zetaMul_eq (h : S.IsFn f) : x (S.zetaMul f) = dv x f S.zeta := Lev.apply_zetaMul h x
@[simp] theorem pointDerivative_one (μ) : dv x 1 μ = x μ := by rw [dv, Lev.int_one, Pt.aug_taylor]
theorem dv_add_right (h : S.IsFn f) (μ ν) : dv x f (μ + ν) = dv x f μ + dv x f ν := by rw [dv, map_add]; exact moment_add_left _ _ h.continuous
theorem dv_add_left (h : S.IsFn f) (h' : S.IsFn f') (μ) : dv x (f + f') μ = dv x f μ + dv x f' μ := h.int_add _ h'
theorem dv_smul_left (h : S.IsFn f) (c : ℤ_[p]) (μ) : dv x (c • f) μ = fp R (PadicInt.toZMod c) * dv x f μ := by rw [dv, h.int_smul, eq_fp]; rfl
theorem derivative_congr (h : S.IsFn f) (h' : S.IsFn f') (e : bar f = bar f') (μ) : dv x f μ = dv x f' μ := eq_of_dvd (h.p_dvd_int_sub _ h' (congrFun e))
theorem int_of (h : S.IsFn f) (r : R) (g) : S.int (algebraMap R _ r * of R (S.toCl g)) f = r * fp R (bar f g) := by
  obtain ⟨c, rfl⟩ := h
  rw [Lev.int_comp, ← Algebra.smul_def, moment_smul_left _ c.continuous, measureIntegral_of c.continuous, eq_fp]; rfl
theorem pointDerivative_of (h : S.IsFn f) (g) : dv x f (of _ (S.toCl g)) = chi x g * fp R (bar f g) := by rw [dv, Pt.taylor_of, int_of h]; rfl
theorem dv_one_eq_fp_bar (h : S.IsFn f) : dv x f 1 = fp R (bar f 1) := by simpa using pointDerivative_of x h 1
theorem map_pointDerivative (h : S.IsFn f) (φ : R →+* R') (μ) : φ (dv x f μ) = dv (φ.comp x) f μ :=
  by rw [dv, dv, Lev.map_int _ h, show φ.comp x = Pt.map x φ from rfl, Pt.taylor_map, Pt.map_apply]
def mulBy (f : F.G → ℤ_[p]) (μ : S.Λ) : S.Λ := S.int ((Pt.univ ℤ_[p] S.LevelClassGroup).taylor μ) f
theorem mulBy_eq (h : S.IsFn f) (μ) : x (mulBy f μ) = dv x f μ := by rw [mulBy, Lev.map_int _ h, ← Pt.taylor_apply, dv]
theorem dv_mul_eq_sum {ι : Type} [Fintype ι] (hf : S.IsFn f) (u v : ι → F.G → ℤ_[p]) (hu : ∀ i, S.IsFn (u i) ∧ S.IsFn (v i))
    (h : ∀ a b, PadicInt.toZMod (f (a * b)) = PadicInt.toZMod (∑ i, u i a * v i b)) (μ ν) : dv x f (μ * ν) = ∑ i, dv x (u i) μ * dv x (v i) ν := by
  rw [dv, map_mul]
  exact eq_of_dvd (hf.dvd_int_mul _ _ u v p hu fun a b => Lev.Sd.p_dvd (by rw [map_sub, h, sub_self]))
theorem IsDir.mul (h : IsDir S f) (μ ν) : dv x f (μ * ν) = x μ * dv x f ν + dv x f μ * x ν := by
  simpa using dv_mul_eq_sum x h.fn ![1, f] ![f, 1] (by simp [h.fn, Lev.isFn_one]) (fun a b => by simp [h.eq, add_comm]) μ ν
theorem IsDir.mul₂ (h : IsDir S f) (h' : IsDir S f') (μ ν) :
    dv x (f * f') (μ * ν) = x μ * dv x (f * f') ν + dv x f μ * dv x f' ν + dv x f' μ * dv x f ν + dv x (f * f') μ * x ν := by
  simpa [Fin.sum_univ_four] using dv_mul_eq_sum x (h.fn.mul h'.fn) ![1, f, f', f * f'] ![f * f', f', f, 1]
    (by simp [Fin.forall_fin_succ, h.fn, h'.fn, h.fn.mul h'.fn, Lev.isFn_one]) (fun a b => by simp [Fin.sum_univ_four, h.eq, h'.eq]; ring) μ ν
theorem IsDir.dzeta_bar_eq_zetaMul (h : IsDir S f) : x (S.zetaDifferential (bar f)) = x (S.zetaMul f) := by
  rw [zetaMul_eq x h.fn, ← derivative_congr x (dir_up h.mem).fn h.fn (bar_up _)]; exact zetaMul_eq x (dir_up h.mem).fn

theorem dv_pull_eq_of_subset {S' : F'.Lev} (le : F' ≤ F) (s : S.set ⊆ S'.set) (h : S.IsFn f) (μ) :
    dv (S := S') (Pt.pull x (Cl.map le s)) (f ∘ Fld.res le) μ = dv x f (push ℤ_[p] (Cl.map le s) μ) := by
  obtain ⟨c, rfl⟩ := h
  have : (c ∘ S.toCl) ∘ Fld.res le = (c ∘ Cl.map (K := F.G) (L := F'.G) le s) ∘ S'.toCl := funext fun g => congrArg c (C.map_toCl le s g).symm
  rw [dv, dv, this, Lev.int_comp, Lev.int_comp, ← moment_push c.continuous]
  rw [← Pt.pull_apply, Pt.taylor_pull, Pt.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
theorem dv_comp_down (le : S ≤ T) (h : S.IsFn f) (μ) : dv (x.comp (down le)) f μ = dv x f (down le μ) := dv_pull_eq_of_subset x le_rfl le h μ
theorem dv_comp_norm (le : F' ≤ F) (h : S.IsFn f) (μ) : dv (x.comp (norm S le)) (f ∘ Fld.res le) μ = dv x f (norm S le μ) :=
  dv_pull_eq_of_subset (S' := S.above le) x le le_rfl h μ
theorem zetaMul_down (le : S ≤ T) (h : S.IsFn f) : x (down le (T.zetaMul f)) = dv x f (down le T.zeta) :=
  (zetaMul_eq (x.comp (down le)) (h.mono le)).trans (dv_comp_down x le h _)

@[simp] theorem down_of (le : S ≤ T) (g) : down le (of _ (T.toCl g)) = of _ (S.toCl g) := (push_of ..).trans (congrArg _ (Lev.Sd.lower_toCl le g))
@[simp] theorem norm_of (le : F' ≤ F) (g) : norm S le (of _ ((S.above le).toCl g)) = of _ (S.toCl (Fld.res le g)) :=
  (push_of ..).trans (congrArg _ (C.map_toCl le _ g))
omit [CharP R p] in
@[simp] theorem chi_down (le : S ≤ T) : chi (x.comp (down le)) = chi x := MonoidHom.ext fun g => congrArg x (down_of le g)
omit [CharP R p] in
theorem chi_norm (le : F' ≤ F) : chi (x.comp (norm S le)) = (chi x).comp (Fld.res le).toMonoidHom := MonoidHom.ext fun g => congrArg x (norm_of le g)

theorem collides_smul {g} (hg : g ∈ F.G) (h : S.Collides 𝔭 (g • w)) : S.Collides 𝔭 w := fun a ha => by
  have := h (⟨g, hg⟩ * a * ⟨g, hg⟩⁻¹) (Place.conj_mem_D_smul.2 ha)
  rwa [map_mul S.toCl, map_mul S.toCl, map_inv, mul_inv_cancel_comm] at this

theorem D_le {φ : F.G} (hφ : w.IsFrob F.G φ) {H : Subgroup F.G} (c : IsClosed (H : Set F.G)) (hI : ∀ g : F.G, ↑g ∈ w.I → g ∈ H) (h : φ ∈ H)
    (g : F.G) (hg : ↑g ∈ w.D) : g ∈ H :=
  (Subgroup.mem_map_iff_mem F.G.subtype_injective).1 <|
    hφ.D_le (isClosed_map_subtype c) (fun a ha => ⟨⟨a, ha.2⟩, hI _ ha.1, rfl⟩) ⟨_, h, rfl⟩ ⟨hg, g.2⟩

theorem collides_frob (hw : w ∉ S) {φ : F.G} (hφ : w.IsFrob F.G φ) : S.Collides 𝔭 w ↔ of ℤ_[p] (S.toCl φ) - 1 ∈ 𝔭 :=
  ⟨fun h => h _ hφ.mem_D, fun h g hg => Lev.Sd.character_eq_one_iff_sub_one_mem.1 <| D_le hφ (H := (Lev.Sd.ch 𝔭).ker.comap S.toCl.toMonoidHom)
    ((Lev.Sd.isClosed_ker 𝔭).preimage S.toCl.continuous) (fun _ k => (congrArg (Lev.Sd.ch 𝔭) (toCl_inertia hw k)).trans (map_one _))
    (Lev.Sd.character_eq_one_iff_sub_one_mem.2 h) g hg⟩

theorem cl_ext {Γ : Type} [Group Γ] [TopologicalSpace Γ] {a b : S.LevelClassGroup →ₜ* Γ} (h : ∀ g, a (S.toCl g) = b (S.toCl g)) : a = b :=
  ContinuousMonoidHom.ext ((toCl_surjective _ _).forall.2 h)

omit [Fact p.Prime] in
theorem push_map_map {K L M : Subgroup (𝔾 p)} {A B C : Set (Place p)} (h : L ≤ K) (h' : M ≤ L) (s : A ⊆ B) (s' : B ⊆ C) {O : Type} [CommRing O] (μ) :
    push O (Cl.map h s) (push O (Cl.map h' s') μ) = push O (Cl.map (h'.trans h) (s.trans s')) μ := by
  rw [push_push]
  exact congrArg (push O · μ) (ContinuousMonoidHom.ext ((toCl_surjective _ _).forall.2 fun g => by simp; rfl))
end AuxiliaryPrimeTowers
open AuxiliaryPrimeTowers

theorem down_down (h : S ≤ T) (h' : T ≤ V) : (down h).comp (down h') = down (h.trans h') := RingHom.ext fun μ =>
  push_map_map (le_refl F.G) (le_refl F.G) (A := S.set) (B := T.set) (C := V.set) h h' μ
theorem down_self : down (le_refl S) = .id _ := by
  rw [down, show Lev.lower (le_refl S) = .id _ from cl_ext (Lev.Sd.lower_toCl _)]; exact Pt.pull_id (.univ _ _)
theorem norm_down (h : S ≤ T) (le : F' ≤ F) :
    (norm S le).comp (down (S := S.above le) (T := T.above le) h) = (down h).comp (norm T le) :=
  RingHom.ext fun μ => (push_map_map (K := F.G) le (le_refl F'.G) (A := S.set) (B := S.set) (C := T.set) le_rfl h μ).trans
    (push_map_map (M := F'.G) (le_refl F.G) le (A := S.set) (B := T.set) (C := T.set) h le_rfl μ).symm
theorem comap_down_down (h : S ≤ T) (h' : T ≤ V) : (𝔭.comap (down h)).comap (down h') = 𝔭.comap (down (h.trans h')) := by
  rw [Ideal.comap_comap, down_down]
theorem collides_down (h : S ≤ T) : T.Collides (𝔭.comap (down h)) w ↔ S.Collides 𝔭 w := by
  simp only [Lev.Collides, Ideal.mem_comap, map_sub, map_one, down_of]
theorem IsPlain.up (h𝔭 : IsPlain S 𝔭) (h : S ≤ T) : IsPlain T (𝔭.comap (down h)) :=
  ⟨h𝔭.prime.comap _, by simpa using h𝔭.p_mem, by simpa only [Ideal.mem_comap, map_sub, map_one, down_of] using h𝔭.moves⟩

theorem exists_euler (h : S ≤ T) : ∃ e, down h T.zeta = e * S.zeta ∧ ∀ 𝔭 : Ideal S.Λ, 𝔭.IsPrime → (e ∉ 𝔭 ↔ Spares S T 𝔭) := by
  refine S.induction_add (P := fun T => ∀ h : S ≤ T, ∃ e, down h T.zeta = e * S.zeta ∧ ∀ 𝔭 : Ideal S.Λ, 𝔭.IsPrime → (e ∉ 𝔭 ↔ Spares S T 𝔭)) h
    (fun _ => ⟨1, by rw [down_self, one_mul]; rfl, fun _ k => iff_of_true k.one_notMem fun _ a b => (b a).elim⟩) (fun V le _ w _ hw ih le' => ?_) h
  obtain ⟨e, he, sp⟩ := ih le
  obtain ⟨φ, hφ⟩ := w.exists_isFrob F.K
  lift φ to F.G using hφ.mem
  obtain ⟨u, hu⟩ : Associated ((1 - of ℤ_[p] (V.toCl φ)) * V.zeta) (down (V.le_add w) (V.add w).zeta) :=
    (C.isSys_xi ℤ_[p] F.odd F.le _ V.isLevel w hw φ hφ).symm
  refine ⟨-down le u * (e * (of _ (S.toCl φ) - 1)), ?_, fun 𝔭 k => ?_⟩
  · rw [← down_down le (V.le_add w), RingHom.comp_apply, ← hu]; simp only [map_mul, map_sub, map_one, down_of, he]; ring
  rw [Ideal.unit_mul_mem_iff_mem _ (u.isUnit.map _).neg, k.mul_mem_iff_mem_or_mem, not_or, sp _ k, ← collides_frob (fun h => hw (le h)) hφ]
  exact ⟨fun a v hv n => Or.elim hv (a.1 v · n) fun ⟨g, hg, e⟩ c => a.2 (collides_smul hg (e ▸ c)),
    fun a => ⟨fun v hv => a v (.inl hv), a w (V.mem_add_self w) fun h => hw (le h)⟩⟩

theorem Spares.euler (hs : Spares S T 𝔭) (k : 𝔭.IsPrime) (h : S ≤ T) : ∃ e ∉ 𝔭, down h T.zeta = e * S.zeta :=
  (exists_euler h).imp fun _ a => ⟨(a.2 _ k).2 hs, a.1⟩
theorem Spares.up (hs : Spares S V 𝔭) (h : S ≤ T) : Spares T V (𝔭.comap (down h)) := fun w a b => (collides_down h).not.2 (hs w a fun k => b (h k))
theorem Spares.anti (hs : Spares S V 𝔭) (h : T ≤ V) : Spares S T 𝔭 := fun w a => hs w (h a)

theorem zeta_mem_down [𝔭.IsPrime] (h : S ≤ T) (hs : Spares S T 𝔭) : T.zeta ∈ 𝔭.comap (down h) ↔ S.zeta ∈ 𝔭 := by
  obtain ⟨e, ne, he⟩ := hs.euler ‹_› h
  rw [Ideal.mem_comap, he, Ideal.IsPrime.mul_mem_iff_mem_or_mem ‹_›, or_iff_right ne]

theorem zetaMul_mem_down (h𝔭 : S.IsZero 𝔭) (h : S ≤ T) (hs : Spares S T 𝔭) {f} (hf : IsDir S f) : T.zetaMul f ∈ 𝔭.comap (down h) ↔ S.zetaMul f ∈ 𝔭 := by
  obtain ⟨Ω, _, _, x, rfl⟩ := exists_point 𝔭 h𝔭.prime h𝔭.p_mem
  obtain ⟨e, ne : x e ≠ 0, he⟩ := hs.euler h𝔭.prime h
  simp [zetaMul_down x h hf.fn, zetaMul_eq x hf.fn, he, hf.mul, ne, show x _ = 0 from h𝔭.zeta_mem]

theorem dzeta_mem_down (h𝔭 : S.IsZero 𝔭) (h : S ≤ T) (hs : Spares S T 𝔭) {η} (hη : η ∈ S.homs (ZMod p)) :
    T.zetaDifferential η ∈ 𝔭.comap (down h) ↔ S.zetaDifferential η ∈ 𝔭 := zetaMul_mem_down h𝔭 h hs (dir_up hη)

theorem zetaMul_mem_congr (hp : (p : S.Λ) ∈ 𝔭) {f f'} (h : S.IsFn f) (h' : S.IsFn f') (e : bar f = bar f') : S.zetaMul f ∈ 𝔭 ↔ S.zetaMul f' ∈ 𝔭 :=
  have : S.zetaMul f - S.zetaMul f' ∈ 𝔭 := 𝔭.mem_of_dvd (h.p_dvd_int_sub _ h' (congrFun e)) hp
  ⟨fun k => (Submodule.sub_mem_iff_right _ k).1 this, fun k => (Submodule.sub_mem_iff_left _ k).1 this⟩
theorem dzeta_bar_mem (hp : (p : S.Λ) ∈ 𝔭) {η} (hη : η ∈ S.homs ℤ_[p]) : S.zetaDifferential (bar η) ∈ 𝔭 ↔ S.zetaMul η ∈ 𝔭 :=
  zetaMul_mem_congr hp (dir_up (dir_hom hη).mem).fn (dir_hom hη).fn (bar_up _)
theorem dzeta_σ_mem (hp : (p : S.Λ) ∈ 𝔭) : S.zetaDifferential F.σ ∈ 𝔭 ↔ S.zeta' ∈ 𝔭 := zetaMul_mem_congr hp (dir_up S.σ_mem).fn Lev.isFn_dε (bar_up _)

theorem isZero_up (h𝔭 : S.IsZero 𝔭) (h : S ≤ T) (hs : Spares S T 𝔭) : T.IsZero (𝔭.comap (down h)) :=
  have := h𝔭.prime
  ⟨this.comap _, by simpa using h𝔭.p_mem, fun w hw => (collides_down h).not.2 ((em _).elim (h𝔭.free w) (hs w hw)), (zeta_mem_down h hs).2 h𝔭.zeta_mem⟩

theorem SmoothOn.mono {𝓔 𝓔'} (h : SmoothOn S 𝔭 𝓔) (le : 𝓔 ⊆ 𝓔') : SmoothOn S 𝔭 𝓔' := fun a b c k => h a b c fun η m => k η (le m)

theorem SmoothOn.up {𝓔} (k : SmoothOn S 𝔭 𝓔) (le : 𝓔 ⊆ S.homs ℤ_[p]) (h𝔭 : S.IsZero 𝔭) (h' : S.zeta' ∈ 𝔭) (h : S ≤ T) (hs : Spares S T 𝔭) :
    SmoothOn T (𝔭.comap (down h)) 𝓔 := by
  obtain ⟨Ω, _, _, x, rfl⟩ := exists_point 𝔭 h𝔭.prime h𝔭.p_mem
  obtain ⟨e, ne : x e ≠ 0, he⟩ := hs.euler h𝔭.prime h
  obtain ⟨e', he'⟩ : ∃ e', x e' = dv x F.dε e :=
    ⟨_, mulBy_eq x Lev.isFn_dε e⟩
  rw [RingHom.mem_ker, zetaMul_eq x Lev.isFn_dε] at h'
  intro a b c H
  obtain ⟨h1, h2⟩ := k (down h a * e + down h b * e') (down h b * e) (down h c) fun η m => (H η m).imp fun n hn => by
    have d := dir_hom (le m)
    simp only [Ideal.mem_comap, RingHom.mem_ker, map_add, map_mul, map_intCast, zetaMul_down x h d.fn, zetaMul_down x h (Lev.isFn_dε.mul d.fn), he, he',
      zetaMul_eq x d.fn, zetaMul_eq x (Lev.isFn_dε.mul d.fn), d.mul, dir_dε.mul₂ x d, h', show x _ = 0 from h𝔭.zeta_mem] at hn ⊢
    linear_combination hn
  have : x (down h b) = 0 := by simpa [ne] using h2
  exact ⟨by simpa [ne, this] using h1, this⟩

theorem AuxiliaryPrimeTowers.exists_eval (n : S.homs ℤ_[p] →+ ZMod p) : ∃ g, ∀ η, n η = bar η.1 g := by
  let r : S.homs ℤ_[p] →+ S.homs (ZMod p) := .mk' (fun η => ⟨_, (dir_hom η.2).mem⟩) fun a b => Subtype.ext (funext fun g => map_add _ _ _)
  have le : r.rangeRestrict.ker ≤ n.ker := fun η h => by
    choose c hc using fun g => Lev.Sd.p_dvd (a := η.1 g) (congrArg (fun z : r.range => z.1.1 g) h)
    have ne := NeZero.ne (p : ℤ_[p])
    have : η = p • ⟨c, fun a b => mul_left_cancel₀ ne (by simp only [mul_add, ← hc, η.2.1]), fun g k => mul_left_cancel₀ ne (by
      rw [← hc, η.2.2 g k, mul_zero])⟩ := Subtype.ext (funext fun g => (hc g).trans (nsmul_eq_mul _ _).symm)
    rw [AddMonoidHom.mem_ker, this, map_nsmul]; simp
  obtain ⟨g, hg⟩ := UnitsAndCharacters.exists_of_ker (fun (g : Additive S.LevelClassGroup) (z : r.range) => ((S.mem_homs_iff.1 z.1.2).choose g.toMul).toAdd) (by simp)
    (fun g a b => by rw [← S.toCl_out g.toMul]; simp only [← fun z : r.range => (S.mem_homs_iff.1 z.1.2).choose_spec]; rfl)
    (r.rangeRestrict.liftOfSurjective r.rangeRestrict_surjective ⟨n, le⟩) (map_add _) fun z h => by
      rw [show z = 0 from Subtype.ext (Subtype.ext (funext fun g => ((S.mem_homs_iff.1 z.1.2).choose_spec g).trans (h (.ofMul _)))), map_zero]
  refine ⟨S.out g.toMul, fun η => Eq.trans ?_ ((S.mem_homs_iff.1 (r η).2).choose_spec _).symm⟩
  rw [S.toCl_out]
  exact ((hg (r.rangeRestrict η)).trans (AddMonoidHom.liftOfRightInverse_comp_apply ..)).symm

theorem isLink_iff : S.IsLink 𝔭 ↔ S.IsZero 𝔭 ∧ S.zeta' ∈ 𝔭 ∧ SmoothOn S 𝔭 (S.homs ℤ_[p]) := by
  suffices S.IsZero 𝔭 → (_ ↔ SmoothOn S 𝔭 (S.homs ℤ_[p])) from ⟨fun h => ⟨h.1, h.2, (this h.1).1 h.3⟩, fun h => ⟨h.1, h.2.1, (this h.1).2 h.2.2⟩⟩
  intro z
  obtain ⟨Ω, _, _, x, rfl⟩ := exists_point 𝔭 z.prime z.p_mem
  have al a : x (algebraMap ℤ_[p] _ a) = _ := eq_fp (x.comp (algebraMap ℤ_[p] _)) a
  simp only [SmoothOn, RingHom.mem_ker, map_add, map_mul, al, map_intCast]
  refine ⟨fun h a b c k => ?_, fun h a b c g k => h a b c fun η m => (ZMod.intCast_surjective (PadicInt.toZMod (η g))).imp fun n e => by
    simpa only [← e, map_intCast] using k η m⟩
  choose n hn using k
  by_cases c0 : x c = 0
  · exact h a b c 1 fun η m => by simpa only [c0, zero_mul] using hn η m
  obtain ⟨g, hg⟩ := exists_eval (S := S) (.mk' (fun η => n η η.2) fun u v => (fp Ω).injective (mul_left_cancel₀ c0 (by
    have hu := (dir_hom u.2).fn; have hv := (dir_hom v.2).fn
    have h1 := hn _ u.2; have h2 := hn _ v.2; have h3 := hn (u.1 + v.1) (u + v).2
    simp only [Lev.zetaMul, mul_add, hu.int_add _ hv, (Lev.isFn_dε.mul hu).int_add _ (Lev.isFn_dε.mul hv), map_add, map_intCast, Submodule.coe_add] at h1 h2 h3 ⊢
    linear_combination h3 - h1 - h2)))
  exact h a b c g fun η m => by rw [← show (n η m : ZMod p) = PadicInt.toZMod (η g) from hg ⟨η, m⟩, map_intCast]; exact hn η m

theorem isLink_up (h𝔭 : S.IsLink 𝔭) (h : S ≤ T) (hs : Spares S T 𝔭) : T.IsLink (𝔭.comap (down h)) :=
  have ⟨a, b, c⟩ := isLink_iff.1 h𝔭
  isLink_iff.2 ⟨isZero_up a h hs, (zetaMul_mem_down a h hs dir_dε).2 b, (c.up le_rfl a b h hs).mono (S.homs_mono h)⟩

theorem isSeed_up {ℓ : Fin N → Fin N → Ideal S.Λ} [∀ i j, (ℓ i j).IsPrime] (hℓ : S.IsSeed ℓ) (h : S ≤ T)
    (hs : ∀ i j, i < j → Spares S T (ℓ i j)) : T.IsSeed fun i j => (ℓ i j).comap (down h) := fun j hj =>
  (hℓ j hj).imp fun i ⟨a, b, c⟩ => ⟨a, isLink_up b h (hs i j a), fun k lt z => c k lt ((zeta_mem_down h (hs k j lt)).1 z)⟩

end ArtinAllFields.BaseChange₃
