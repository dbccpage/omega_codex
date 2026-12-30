import Gln.GaussianModel.Arakelov.Currents.CycleModels.MeanVolumes
import Gln.GaussianModel.Arakelov.Currents.CycleModels.ThetaMultiplierComplex

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
noncomputable section
namespace Arakelov.Current.Infinite
open Filter Topology Function Finset MulOpposite QuaternionForms GaussianFoundations.Laurent Locus
open GaussianFoundations (Site)
open GaussianVarieties (Qbar Germs)
open GaussianVarieties.Jets (kos kos_apply kos_kos)
open Fintype (card)
variable {σ ι A F R E κ : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] [OpField F] [OpField R] [Algebra Qbar F]
  [Algebra Qbar R] [VField E] [Algebra Qbar ℂ] {γ : Germs F R} {Y : Locus σ ι A} {τ : Maass.Scale} [Divisible τ] {𝔓 : Infinite τ γ E} [Fintype κ] {a b : ι → ℚ} {n r : ℕ}
  {D : MetrisedLineBundle σ ι}

variable (Y 𝔓) in
structure Host where
  {M : Type}
  [group : AddCommGroup M]
  [right : Module (𝒪 E)ᵐᵒᵖ M]
  [left : Module E M]
  [comm : SMulCommClass E (𝒪 E)ᵐᵒᵖ M]
  space : 𝔓.Space M Y

attribute [instance] Host.group Host.right Host.left Host.comm

abbrev Host.pi (H : 𝔓.Host Y) (κ : Type) : 𝔓.Host Y := ⟨H.space.pi κ⟩

@[ext] structure Sheaf (H : 𝔓.Host Y) where
  obj : MetrisedLineBundle σ ι → Submodule (𝒪 E)ᵐᵒᵖ H.M
  stable : H.space.Stable (Y.singles τ) obj
  fixed : 𝔓.Fixed (half 0) obj
  embeds : ∀ D ∈ Y.bounded, Embeds E (obj D)

namespace Sheaf
variable {H H' H'' : 𝔓.Host Y} (S : Sheaf H) (T : Sheaf H') (U : Sheaf H'')

@[simps] def shift (a : ι → ℚ) : Sheaf H := ⟨fun D => S.obj (D + (a, 0)), ⟨And.left, fun h _ _ m => add_right_comm (G := MetrisedLineBundle σ ι) .. ▸ S.stable.mem h _ _ m⟩, fun t _ => S.fixed t _,
  fun _ m => S.embeds _ (add_mem m (degree_mem a))⟩

instance : Bot (Sheaf H) := ⟨⊥, ⟨And.left, fun _ _ => by simp⟩, by simp [Fixed], fun _ _ => ⟨Empty, inferInstance, 0, fun a b _ => Subtype.ext (a.2.trans b.2.symm)⟩⟩

@[simp] theorem bot_obj : (⊥ : Sheaf H).obj D = ⊥ := rfl

@[simps] def pi (S : κ → Sheaf H) : Sheaf (H.pi κ) := ⟨fun D => .pi .univ (S · |>.obj D), ⟨And.left, fun h _ _ m k i => (S k).stable.mem h _ _ (m k i)⟩,
  fun t _ _ m k i => (S k).fixed t _ _ (m k i), fun D m =>
    (Embeds.pi (S · |>.embeds D m)).of (.pi fun k => (LinearMap.proj k).restrict fun _ h => h k trivial) fun _ _ e => Subtype.ext (funext fun k => congr(($e k).1))⟩

structure Hom where
  map : H.M →ₗ[(𝒪 E)ᵐᵒᵖ] H'.M
  form (f m) : map (H.space.form f m) = H'.space.form f (map m)
  const (t m) : map (𝔓.consts (half 0) t • m) = 𝔓.consts (half 0) t • map m
  mem (D : MetrisedLineBundle σ ι) : ∀ m ∈ S.obj D, map m ∈ T.obj D

abbrev defect (a : ι → ℚ) := koszulHomologySize Rk H.space.axis S.obj .unit (a, 0)

def Good (a : ι → ℚ) : Prop := ∀ b ≥ a, S.defect b = 0

def rank (a : ι → ℚ) : ℝ := (Rk (S.obj (a, 0)) ⊥).toReal

abbrev mod := S.stable.mod S.fixed

theorem isLattice : (𝔓.tensorScalarPowerAction Y).IsLattice S.mod := S.stable.isLattice _ S.embeds

theorem rk_ne_top {X} (l : X ≤ S.obj D) (Z) (m : D ∈ Y.bounded := by simp) : Rk X Z ≠ ⊤ :=
  ne_top_of_le_ne_top ((S.embeds D m).rk_ne_top ⊤ ⊥) ((Rk.mono l bot_le).trans (Rk.top_bot_subtype _).ge)

theorem add_units (a : ι → ℚ) (k : ℤ) : ((a, 0) + k • MetrisedLineBundle.unit : MetrisedLineBundle σ ι) = (a + k, 0) := by bundles

variable {S T U}

namespace Hom
variable (g : S.Hom T)

@[simps] def ker : Sheaf H := ⟨(S.obj · ⊓ g.map.ker), ⟨And.left, fun h _ _ ⟨m, (z : _ = _)⟩ => ⟨S.stable.mem h _ _ m, by simp [g.form, z]⟩⟩,
  fun t _ _ ⟨m, (z : _ = _)⟩ => ⟨S.fixed t _ _ m, by simp [g.const, z]⟩, fun D m => (S.embeds D m).of _ (Submodule.inclusion_injective inf_le_left)⟩

@[simps] def incl {T : Sheaf H} (l : S.obj ≤ T.obj) : S.Hom T := ⟨.id, fun _ _ => rfl, fun _ _ => rfl, l⟩

def shift (a) : (S.shift a).Hom (T.shift a) := ⟨g.map, g.form, g.const, fun _ => g.mem _⟩

def mod : S.mod.Hom T.mod := .ofTensor (fun D => g.map.restrict (g.mem D)) fun _ _ _ h t m => Subtype.ext <|
  (congrArg g.map (S.stable.mod_act _ h t m)).trans (.trans (by rw [g.form, g.const]; rfl) (T.stable.mod_act _ h t _).symm)

theorem map_le : (S.obj D).map g.map ≤ T.obj D := Submodule.map_le_iff_le_comap.2 (g.mem D)

end Hom

theorem kos_mem {z : Fin r → Y.tame τ} {u} (h : ∀ j, z j ∈ (keeps S.obj H.space.form).deg u) : ∀ c ∈ chains _ S.obj u D, kos (H.space.form <| z ·) c ∈ chains _ S.obj u D := fun c m V _ =>
  (kos_apply (H.space.form <| z ·) c V).symm ▸ sum_mem fun j i => zsmul_mem ((congrArg S.obj (by rw [← card_erase_add_one i]; module)).le (h j _ _ (m (V.erase j) trivial))) _

theorem Hom.good (g : S.Hom T) (p : g.ker.Good a) (q : S.Good a) (onto : ∀ b ≥ a, Rk (T.obj (b, 0)) ((S.obj (b, 0)).map g.map) = 0) : T.Good a := fun b l => by
  have k := kos_mem (D := (b, 0)) fun j => S.stable.mem ((Y.frame τ).mem j)
  obtain ⟨u, v, x, y, z⟩ := Rk.hexagon (f := g.map.compLeft _) (d' := kos H'.space.axis) (kos_kos fun _ _ => H.space.commute ..) (fun _ => by ext; simp [kos_apply, g.form]) k k
  have x := (add_eq_zero.1 (x.symm.trans (q b l))).2
  have z := (add_eq_zero.1 (z.symm.trans (.trans (by congr 1 <;> ext <;> simp [funext_iff, forall_and]) (p b l)))).1
  have e : (chains _ S.obj .unit (b, 0)).map (g.map.compLeft _) = chains (Fin (card σ + 1)) (S.obj · |>.map g.map) .unit (b, 0) := by ext; simp [funext_iff, Classical.skolem, forall_and]
  rw [x, z, add_zero, e] at y
  refine bot_unique ((Rk.le_inf_add _ (chains _ (S.obj · |>.map g.map) .unit (b, 0)) _).trans (add_nonpos ((Rk.mono_left inf_le_left).trans ?_)
    (y ▸ Rk.mono (fun _ h => ⟨h.2, h.1.2⟩) (Submodule.map_mono (Submodule.pi_mono fun _ _ => g.map_le)))))
  exact ((Rk.pi ..).trans (sum_eq_zero fun V _ => by rw [← natCast_zsmul, add_units]; exact onto _ (le_add_of_le_of_nonneg l (by simp)))).le

structure Near (i : S.Hom T) (g : T.Hom U) (a : ι → ℚ) (ε : ENNReal) : Prop where
  defects : S.defect a ≤ ε ∧ T.defect a ≤ ε ∧ U.defect a ≤ ε
  onto : Rk (U.obj (a, 0)) ((T.obj (a, 0)).map g.map) ≤ ε
  exact : Rk (g.ker.obj (a, 0)) ((S.obj (a, 0)).map i.map) ≤ ε

structure Adds (φ : ∀ ⦃H : 𝔓.Host Y⦄, Sheaf H → (ι → ℚ) → ℝ) (n : ℕ) : Prop where
  shift {H : 𝔓.Host Y} (S : Sheaf H) (a b : ι → ℚ) : φ (S.shift b) a = φ S (a + b)
  add' {H H' H'' : 𝔓.Host Y} {S : Sheaf H} {T : Sheaf H'} {U : Sheaf H''} (i : S.Hom T) (g : T.Hom U) {a : ι → ℚ} : Injective i.map → (∀ D, ∀ m ∈ S.obj D, g.map (i.map m) = 0) →
    (∀ k : ℚ, |k| ≤ n → Near i g (a + k • 1) 0) → φ T a = φ S a + φ U a

theorem sub_le_add {k : ℚ} (l : |k| ≤ n) : a - n ≤ a + k • 1 := fun j => by simp; linarith [abs_le.1 l]

theorem good_of_bot (h : ∀ D, S.obj D = ⊥) : S.Good a := fun _ _ => by simp [koszulHomologySize, chains, h, Gauge.homology]

theorem Good.mono (h : S.Good a) (l : a ≤ b) : S.Good b := fun c k => h c (l.trans k)

theorem defect_shift : (S.shift b).defect a = S.defect (a + b) := koszulHomologySize_congr _ fun _ _ => congrArg S.obj (by bundles)

theorem Good.shift (h : S.Good (a + b)) : (S.shift b).Good a := fun _ l => defect_shift.trans (h _ (add_le_add l le_rfl))

theorem Good.pi {S : κ → Sheaf H} (h : ∀ k, (S k).Good a) : (pi S).Good a := fun b l => bot_unique <|
  (homology_eq Rk (T := .pi (S · |>.stable.base)) (s := (Y.frame τ).form) (z := (H.pi κ).space.axis) (L := (Sheaf.pi S).obj) (fun D => .piMap fun k => ((S k).obj D).subtype) (fun _ => .piMap fun _ => Subtype.val_injective)
    (fun _ => Submodule.ext fun m => ⟨fun ⟨v, e⟩ => e ▸ fun k _ => (v k).2, fun h => ⟨(⟨_, h · trivial⟩), rfl⟩⟩)
    fun _ _ j _ e => funext fun k => (S k).stable.base_act ((Y.frame τ).maps j e) _).ge.trans
      ((Graded.Mod.homology_pi ..).trans (sum_eq_zero fun k _ => ((S k).stable.koszulHomologySize_base _).trans (h k b l)).le)

namespace Adds
variable {φ : ∀ ⦃H : 𝔓.Host Y⦄, Sheaf H → (ι → ℚ) → ℝ} (h : Adds φ n)
include h

theorem add (i : S.Hom T) (g : T.Hom U) (inj : Injective i.map) (z : ∀ D, ∀ m ∈ S.obj D, g.map (i.map m) = 0) (k : ∀ b ≥ a - n, Near i g b 0) : φ T a = φ S a + φ U a :=
  h.add' i g inj z fun _ l => k _ (sub_le_add l)

theorem zero (z : ∀ D, S.obj D = ⊥) : φ S a = 0 := left_eq_add.1 <| h.add (.incl le_rfl) (.incl le_rfl) injective_id (by simp [z]) fun b l =>
  ⟨by simp [good_of_bot z b l], by simp [z], by simp [z]⟩

theorem congr (i : S.Hom T) (inj : Injective i.map) (near : ∀ k : ℚ, |k| ≤ n → letI b := a + k • 1; S.defect b = 0 ∧ T.defect b = 0 ∧ Rk (T.obj (b, 0)) ((S.obj (b, 0)).map i.map) = 0) :
    φ T a = φ S a := (h.add' (U := (⊥ : Sheaf H)) i ⟨0, by simp, by simp, by simp⟩ inj (by simp) fun k l => have ⟨p, q, onto⟩ := near k l
  ⟨⟨p.le, q.le, (good_of_bot (by simp) _ le_rfl).le⟩, by simp, by simpa using onto⟩).trans (by rw [h.zero (S := ⊥) (by simp), add_zero])

theorem pi {S : κ → Sheaf H} (good : ∀ k, (S k).Good (a - n)) : φ (pi S) a = ∑ k, φ (S k) a := by
  classical
  let T (s : Finset κ) := Sheaf.pi fun k => if k ∈ s then S k else ⊥
  have fine s : (T s).Good (a - n) := .pi fun k => by split_ifs; exacts [good k, good_of_bot (by simp)]
  suffices ∀ s, φ (T s) a = ∑ k ∈ s, φ (S k) a by simpa [T] using this univ
  refine Finset.induction (h.zero (by simp [T])) fun j s out ih => ?_
  have mem s D m : m ∈ (T s).obj D ↔ ∀ k, if k ∈ s then m k ∈ (S k).obj D else m k = 0 := forall_congr' fun k => by by_cases k ∈ s <;> simp [*]
  rw [sum_insert out, ← ih]
  let s := LinearMap.single (𝒪 E)ᵐᵒᵖ (fun _ => H.M) j
  let i : (S j).Hom (T (insert j ‹_›)) := ⟨s, fun _ _ => funext fun k => by by_cases e : k = j <;> simp [s, e], fun _ _ => Pi.single_smul' .., fun _ _ m =>
    (mem ..).2 fun k => by by_cases e : k = j <;> simp [s, e, m]⟩
  let g : (T (insert j ‹_›)).Hom (T ‹_›) := ⟨LinearMap.id - s ∘ₗ .proj j, fun _ _ => funext fun k => by by_cases e : k = j <;> simp [s, e], by simp [s, smul_sub, Pi.single_smul'],
    fun _ _ m => (mem ..).2 fun k => by by_cases e : k = j; exacts [by simp [s, e], by simpa [s, e] using (mem ..).1 m k]⟩
  refine h.add i g (Pi.single_injective (M := fun _ => H.M) j) (by simp [i, g, s]) fun b l =>
    ⟨⟨(good j b l).le, (fine _ b l).le, (fine _ b l).le⟩, le_of_eq (Rk.eq_zero fun m n => ⟨m, (mem ..).2 fun k => ?_, by simpa [g, s, out] using (mem ..).1 n j⟩),
      le_of_eq (Rk.eq_zero fun m n => ⟨m j, by simpa using (mem ..).1 n.1 j, (sub_eq_zero.1 n.2).symm⟩)⟩
  have := (mem ..).1 n k
  by_cases e : k = j <;> simp [e, out] at this ⊢ <;> simp [this]

theorem chain {H : ℕ → 𝔓.Host Y} {K : ∀ p, Sheaf (H p)} (d : ∀ p, (K (p + 1)).Hom (K p)) (dd : ∀ p D, ∀ m ∈ (K (p + 2)).obj D, (d p).map ((d (p + 1)).map m) = 0) {N}
    (zero : ∀ D, (K (N + 1)).obj D = ⊥) (good : ∀ p < N, (K (p + 2)).Good (a - n) ∧ ∀ b ≥ a - n, Rk ((d p).ker.obj (b, 0)) (((K (p + 2)).obj (b, 0)).map (d (p + 1)).map) = 0) :
    (d 0).ker.Good (a - n) ∧ φ (d 0).ker a = ∑ q ∈ range N, (-1) ^ q * φ (K (q + 2)) a := by
  induction N generalizing H with
  | zero => exact ⟨good_of_bot (by simp [zero]), h.zero (by simp [zero])⟩
  | succ N ih =>
    obtain ⟨g, e⟩ := ih (H := (H <| · + 1)) (K := fun p => K (p + 1)) (fun p => d (p + 1)) (fun _ => dd _) zero fun p l => good (p + 1) (by omega)
    obtain ⟨p, q⟩ := good 0 N.succ_pos
    let f : (K 2).Hom (d 0).ker := ⟨_, (d 1).form, (d 1).const, fun D m i => ⟨(d 1).mem D m i, dd 0 D m i⟩⟩
    have k := f.good g p q
    have := h.add (S := (d 1).ker) (.incl fun _ => inf_le_left) f injective_id (fun _ _ => And.right) fun b l =>
      ⟨⟨(g b l).le, (p b l).le, (k b l).le⟩, (q b l).le, (Rk.eq_zero (Submodule.map_id _).ge).le⟩
    exact ⟨k, by simp [sum_range_succ', pow_succ, this, ← e]⟩

theorem koszul {z : Fin r → Y.tame τ} {u : ι → ℚ} (pos : 0 ≤ u) (m : ∀ j, (z j).1 ∈ (Y.singles τ).deg (u, 0)) (good : S.Good (a - n))
    (null : ∀ b ≥ a - n, koszulHomologySize Rk (H.space.form <| z ·) S.obj (u, 0) (b, 0) = 0) : ∑ V : Finset (Fin r), (-1) ^ #V * φ S (a + #V • u) = 0 := by
  let T p (V : Finset (Fin r)) := if #V + p = r + 2 then S.shift (#V • u) else ⊥
  have fine p V : (T p V).Good (a - n) := by
    unfold T; split_ifs; exacts [.shift (good.mono (le_add_of_nonneg_right (nsmul_nonneg pos _))), good_of_bot (by simp)]
  have mem p D c : c ∈ (Sheaf.pi (T p)).obj D ↔ c ∈ chains _ S.obj (u, 0) D ∧ ∀ V, #V + p ≠ r + 2 → c V = 0 :=
    .trans (forall_congr' fun V => by by_cases e : #V + p = r + 2 <;> simp +contextual [T, e, -nsmul_eq_mul]) forall_and
  let d p : (Sheaf.pi (T (p + 1))).Hom (.pi (T p)) := ⟨kos (H.space.form <| z ·), fun f _ => by ext; simp [kos_apply, ← Module.End.mul_apply, (H.space.commute f _).eq],
    fun t _ => by ext; simp [kos_apply, smul_sum, smul_comm (𝔓.coef _), consts, H.space.comm], fun D c i => have i := (mem ..).1 i; (mem ..).2
      ⟨kos_mem (S.stable.mem <| m ·) c i.1, fun V n => (kos_apply ..).trans (sum_eq_zero fun j k => by simp [i.2 (V.erase j) (by have := card_erase_add_one k; omega)])⟩⟩
  have := (h.chain (a := a) (H := fun _ => H.pi _) (K := fun p => .pi (T p)) d (fun _ _ c _ => kos_kos (fun _ _ => H.space.commute ..) c) (N := r + 2) (fun D => by simp [T, show ∀ k, k + (r + 2 + 1) ≠ r + 2 by omega])
    fun p _ => ⟨.pi (fine _), fun b l => bot_unique <| .trans (Rk.le_of_map .id (fun c i => by exact ⟨((mem ..).1 i.1).1, i.2⟩) ?_) (null b l).le⟩).2
  · rw [h.zero fun D => by simp [T, fun V : Finset (Fin r) => (Nat.lt_succ_of_le (card_finset_fin_le V)).ne]] at this
    simp only [h.pi (fine _), mul_sum] at this
    rw [← mul_zero ((-1) ^ r), this, sum_comm, mul_sum]
    refine sum_congr rfl fun V _ => ?_
    obtain ⟨q, e⟩ := Nat.exists_eq_add_of_le (card_finset_fin_le V)
    rw [sum_eq_single_of_mem q (by simp; omega) fun p _ n => mul_eq_zero_of_right _ (h.zero (by simp [T, show #V + (p + 2) ≠ r + 2 by omega])), ← mul_assoc]
    simp only [T, show #V + (q + 2) = r + 2 by omega, ite_true, h.shift, congrArg ((-1 : ℝ) ^ ·) e, pow_add, mul_assoc, ← mul_pow]; simp
  rintro c i ⟨y, k, rfl⟩
  refine ⟨fun V => if #V + (p + 2) = r + 2 then y V else 0, (mem ..).2 ⟨fun V _ => ite_mem.2 ⟨fun _ => k V trivial, fun _ => zero_mem _⟩, fun _ n => ite_eq_right n⟩, funext fun V => ?_⟩
  have e : kos (H.space.form <| z ·) y V = if #V + (p + 1) = r + 2 then kos (H.space.form <| z ·) y V else 0 := (ite_eq_left_iff.2 fun n => (((mem ..).1 i.1).2 V n).symm).symm
  rw [e, kos_apply, kos_apply, ite_sum_zero]
  exact sum_congr rfl fun j k => by rw [show #(V.erase j) + (p + 2) = #V + (p + 1) by have := card_erase_add_one k; omega]; split_ifs <;> simp

end Adds

theorem Hom.rank_eq (i : S.Hom T) (inj : Injective i.map) : T.rank a = (Rk (T.obj (a, 0)) ((S.obj (a, 0)).map i.map)).toReal + S.rank a := by
  rw [rank, rank, ← Rk.map_eq inj, Submodule.map_bot, ← Rk.add_of_le i.map_le bot_le, ENNReal.toReal_add (T.rk_ne_top le_rfl _) (T.rk_ne_top i.map_le _)]

theorem Hom.rank_coker (g : S.Hom T) : (Rk (T.obj (a, 0)) ((S.obj (a, 0)).map g.map)).toReal = T.rank a - S.rank a + g.ker.rank a := by
  rw [rank, rank, rank, ← Rk.add_of_le g.map_le bot_le, ← Rk.map_add_ker g.map (S.obj _), ENNReal.toReal_add (T.rk_ne_top le_rfl _) (T.rk_ne_top g.map_le _),
    ENNReal.toReal_add (T.rk_ne_top g.map_le _) (S.rk_ne_top inf_le_left _), ker_obj]; ring

theorem adds_rank : Adds (fun (H : 𝔓.Host Y) => rank (H := H)) 0 := ⟨by simp [rank], fun {_ _ _ S _ _} i g a inj z h => by
  have p := Hom.rank_eq (S := S) (T := g.ker) (a := a) ⟨_, i.form, i.const, fun D m k => ⟨i.mem D m k, z D m k⟩⟩ inj
  have q := g.rank_coker (a := a)
  have h : Near i g a 0 := by simpa using h 0
  rw [le_zero_iff.1 h.exact] at p; rw [le_zero_iff.1 h.onto] at q; simp at p q; linarith⟩

section
variable {e : Site ↪ Site} (k : 𝔓.Fixed e S.obj) (off : Disjoint (Set.range e) (.range (half 0))) {z : Fin (r + 1) → Y.tame τ} {u : ι → ℚ}
  (m : ∀ j, (z j).1 ∈ (Y.singles τ).deg (u, 0)) (K : GaussianVarieties.Heart.Bundle R r)

theorem diff_smul {c : Site ↪ Site} (off : Disjoint (Set.range e) (.range c)) (p t m) : H.space.diff e z K p (𝔓.consts c t • m) = 𝔓.consts c t • H.space.diff e z K p m := by
  have this f m : H.space.toric e z f (𝔓.consts c t • m) = 𝔓.consts c t • H.space.toric e z f m := by
    induction f using Space.toric_induction with
    | const s => simp [smul_smul, ((𝔓.consts_lie e _).apart (𝔓.consts_lie c t) (off.preimage _)).commute.eq]
    | add _ _ p q => simp [p, q]
    | mul _ _ p => rw [Space.toric_mul, Space.toric_mul, p]; exact H.space.comm ..
  ext; simp [Space.diff_apply, this, smul_sum]

theorem rows_eq (p) : (pi fun _ : K.cx.V p => S.shift (K.tw p • u)).obj = Space.rows K (u, 0) S.obj p := by ext1; simp [Space.rows, -zsmul_eq_mul]

def diff (p) : (pi fun _ : K.cx.V (p + 1) => S.shift (K.tw (p + 1) • u)).Hom (pi fun _ : K.cx.V p => S.shift (K.tw p • u)) where
  map := H.space.diff e z K p
  form g _ := by
    have this f m : H.space.toric e z f (H.space.form g m) = H.space.form g (H.space.toric e z f m) := by
      induction f using Space.toric_induction with
      | const s => simp [consts, H.space.comm]
      | add _ _ p q => simp [p, q]
      | mul _ _ p => rw [Space.toric_mul, Space.toric_mul, p]; exact LinearMap.congr_fun (H.space.commute ..) _
    ext; simp [Space.diff_apply, this]
  const := diff_smul K off p
  mem D v i j _ := (H.space.diff_apply ..).symm ▸ sum_mem fun l _ => (congrArg S.obj (by bundles)).le <|
    Theta.toric_induction (C := fun n f => H.space.toric e z f (v l) ∈ S.obj (D + (K.tw (p + 1) • u, 0) + n • (u, 0))) (by simp)
      (fun t => by rw [zero_smul, add_zero, Space.toric_const]; exact k _ _ _ (i l trivial)) (by simp +contextual [add_mem])
      (fun _ j _ h => by rw [Space.toric_mul, add_smul, one_smul, ← add_assoc]; exact S.stable.mem (m j) _ _ h) (K.cx.maps p l j)

abbrev theta := (diff k off m K 0).ker

theorem theta_obj : (theta k off m K).obj = H.space.theta e z K (u, 0) S.obj := funext fun D => congr($(rows_eq K 1) D ⊓ _)

theorem fixed_theta {c} (h : 𝔓.Fixed c S.obj) (d : Disjoint (Set.range e) (.range c)) : 𝔓.Fixed c (theta k off m K).obj := fun t _ _ i =>
  ⟨fun j l => h t _ _ (i.1 j l), (diff_smul K d ..).trans (smul_eq_zero_of_right _ i.2)⟩

variable (z u) in
structure Unimodular : Prop where
  nonneg : 0 ≤ u
  le : u ≤ 1
  mem (j) : (z j).1 ∈ (Y.singles τ).deg (u, 0)
  divide : ∃ c > 0, ∀ j, ∃ g : _ → Single A τ, (∀ k, g k ∈ (Y.singles τ).deg (c • MetrisedLineBundle.unit - (u, 0))) ∧ ∑ k, z k * g k = (Y.seq τ j : Single A τ) ^ c

theorem Unimodular.null (h : Unimodular z u) (good : S.Good a) : ∀ b ≥ a, koszulHomologySize Rk (H.space.form <| z ·) S.obj (u, 0) (b, 0) = 0 := fun b l => by
  obtain ⟨c, pos, d⟩ := h.divide
  have := koszulHomologySize_le (L := S.obj) (ρ := H.space.form) (z := z) (v := (u, 0)) (a := (b, 0)) (ε := 0) Rk pos (fun j => S.stable.mem ((Y.frame τ).mem j)) (fun j => S.stable.mem (h.mem j))
    (fun j => ?_) fun p _ q _ => ?_
  · exact bot_unique (this.trans (mul_zero _).le)
  · obtain ⟨g, m, e⟩ := d j
    exact ⟨fun k => ⟨_, (m k).1⟩, fun k => S.stable.mem (m k), Subtype.ext ((AddSubmonoidClass.coe_finsetSum ..).trans e)⟩
  rw [show (b, 0) + p • (u, 0) + q • (Y.frame τ).unit = (b + p • u + q, 0) by ext <;> simp]
  exact (good _ (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg l (nsmul_nonneg h.1 _)) q.cast_nonneg')).le

variable {K} in
theorem eventually_theta (𝔓 : Infinite τ γ E) (Y : Locus σ ι A) (lin : Theta.IsLinear K) : ∀ᶠ N : ℕ in atTop, ∀ {H : 𝔓.Host Y} {S : Sheaf H} {e} (k : 𝔓.Fixed e S.obj) (off) {z u}
    (m : Unimodular z u) {φ n a}, Adds (𝔓 := 𝔓) φ n → S.Good (a - n - N) → (theta k off m.mem K).Good (a - n) ∧ φ (theta k off m.mem K) a = mix K u (φ S) a := by
  filter_upwards [(eventually_all_finset (range (r + 3))).2 fun p _ => Space.eventually_exact (Y := Y) (G := MetrisedLineBundle σ ι) 𝔓 K p, eventually_ge_atTop (r + 3)]
    with N exact big H S e k off z u m φ n a h good
  have le {b} (l : a - n ≤ b) (k : ℤ) (i : -N ≤ k) : a - n - N ≤ b + k • u := fun j => by
    have p := l j; have q := m.1 j; have s := m.2 j; qify at i; simp at p q s ⊢; nlinarith [Nat.cast_nonneg (α := ℚ) N]
  have fine p : (S.shift (K.tw (p + 2) • u)).Good (a - n) := .shift (good.mono (le le_rfl _ (by rw [lin.tw]; omega)))
  have := lin.finite _ le_rfl
  refine (h.chain (H := fun p => H.pi (K.cx.V p)) (K := fun p => pi fun _ : K.cx.V p => S.shift (K.tw p • u)) (diff k off m.mem K) (N := r + 3) (fun p D v i => ?_) (fun _ => Subsingleton.elim ..) fun p l => ⟨.pi fun _ => fine p, fun b i => ?_⟩).imp_right (·.trans ?_)
  · obtain ⟨_, h⟩ := (Space.eventually_exact (Y := Y) (G := MetrisedLineBundle σ ι) 𝔓 K p).exists
    exact ((h (z := z) (u := (u, 0)) k (fun j => S.stable.mem (m.mem j)) D).1 ⟨v, rows_eq (S := S) K _ ▸ i, rfl⟩).2
  · rw [Hom.ker_obj, rows_eq, rows_eq]
    refine (exact p (mem_range.2 l) (z := z) (u := (u, 0)) k (fun j => S.stable.mem (m.mem j)) _).2 fun k l => ?_
    rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]; exact m.null good _ (le i k (abs_le.1 l).1)
  simp [h.pi fun _ => fine _, h.shift, mix, sum_range_succ _ (r + 2), mul_assoc, -zsmul_eq_mul]

end

variable [Y.Manifold] [Theta.Multipliers R]

variable (𝔓 Y) in
def _root_.Arakelov.Current.Infinite.test : (𝔓.tensorScalarPowerAction Y).Test := ((𝔓.tensorScalarPowerAction Y).exists_test ((𝔓.tensorScalarPowerAction Y).eventually_sum 2).exists.choose).choose

def mean (p : Y.Probe) ⦃H : 𝔓.Host Y⦄ (S : Sheaf H) (a : ι → ℚ) : ℝ := p.sum ((𝔓.test Y).round.mean (S.shift a).mod)

variable (𝔓) in
theorem exists_near (p : Y.Probe) : ∃ C, ∀ {H H' H'' : 𝔓.Host Y} {S : Sheaf H} {T : Sheaf H'} {U : Sheaf H''} (i : S.Hom T) (g : T.Hom U) {a ε}, 0 ≤ ε → Injective i.map →
    (∀ D, ∀ m ∈ S.obj D, g.map (i.map m) = 0) → (∀ k : ℤ, |k| ≤ (𝔓.test Y).n → Near i g (a + k) (.ofReal ε)) → |mean p T a - mean p S a - mean p U a| ≤ C * ε :=
  ((𝔓.test Y).additive p).imp fun C h _ _ _ S T U i g a ε pos inj z near => by
    refine ge_of_tendsto (x := 𝓝[>] ε) ((continuous_const_mul C).continuousWithinAt) (eventually_nhdsWithin_of_forall fun δ lt => ?_)
    refine h (i.shift a).mod (g.shift a).mod δ (pos.trans_lt lt) (isLattice _) (isLattice _) (fun _ _ _ e => Subtype.ext (inj congr(($e).1))) (fun _ m => Subtype.ext (z _ _ m.2))
      (Space.Stable.torsionFree _ _ _) (Space.Stable.torsionFree _ _ _) fun k l => le_trans ?_ (ENNReal.ofReal_le_ofReal lt.le)
    obtain ⟨⟨d, d', d''⟩, onto, exact⟩ := near k l
    have e {H : 𝔓.Host Y} (S : Sheaf H) : (S.shift a).mod.koszulDefect Rk ((Y.frame τ).tensor R) (k • .unit) = S.defect (a + k) :=
      (Space.Stable.koszulHomologySize_mod ..).trans (koszulHomologySize_congr _ fun _ _ => congrArg S.obj (by bundles))
    rw [← add_units, add_comm] at onto exact
    exact sup_le (sup_le (sup_le (sup_le ((e S).trans_le d) ((e T).trans_le d')) ((e U).trans_le d''))
      (onto.trans' (Rk.le_of_map (U.obj _).subtype (fun m _ => m.2) fun _ _ ⟨v, m, e⟩ => ⟨⟨v, m⟩, Subtype.ext e⟩)))
      (exact.trans' (Rk.le_of_map (T.obj _).subtype (fun m (z : _ = _) => ⟨m.2, congrArg Subtype.val z⟩) fun _ _ ⟨v, m, e⟩ => ⟨⟨v, m⟩, Subtype.ext e⟩))

theorem adds_mean (p : Y.Probe) : Adds (mean (𝔓 := 𝔓) p) (𝔓.test Y).n := by
  obtain ⟨C, h⟩ := exists_near 𝔓 p
  refine ⟨fun S a b => by rw [mean, mean, show (S.shift b).shift a = S.shift (a + b) from Sheaf.ext (funext (by simp [add_assoc]))], fun i g a inj z near => ?_⟩
  simpa [sub_sub, sub_eq_zero] using h i g le_rfl inj z fun k l => by simpa [Int.cast_smul_eq_zsmul] using near k (mod_cast l)

end Sheaf
end Arakelov.Current.Infinite
