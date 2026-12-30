import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.LatticeThickening
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Lifts.ConstantCorner
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Lifts.PolynomialsAndScalars
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Denominators
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.ExactRelations

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Diagonal PartialClassEmbedding Pairing
open Words (length)
open scoped ENNReal

theorem keeps_within {C F A : Type} [OpField C] [OpField F] [Consts C F] [Serves C F] {𝒮 : Set F} {𝒱 : FormsAsCovers.Bound.Flat.Values} [AddCommGroup A] [Module 𝒱.R A]
    (x : F →+* Module.End 𝒱.R A) {T K B : Submodule 𝒱.R A} (copy : ∀ γ : 𝔖, ∀ s ∈ 𝒮, γ • s ∈ 𝒮) (closed : (length 𝒱).closure T ≤ T) (le : ∀ s ∈ 𝒮, K ≤ T.comap (x (ev s)))
    (fin : ∃ s : ℕ → 𝒮, length 𝒱 (B ⊓ ⨅ j, T.comap (x (ev (s j).1))) K ≠ ⊤) (const : ∀ c, ∀ U ∈ [T, K, B], U ≤ U.comap (x (ev (emb C _ c)))) {k} (keeps : T ≤ T.comap (x k))
    {v} (mem : x k v ∈ B) (h : ∀ s ∈ 𝒮, x (ev s) v ∈ T) : ∀ s ∈ 𝒮, x (ev s) (x k v) ∈ T := fun σ m => by
  let S (s : ℕ → F) := B ⊓ ⨅ j, T.comap (x (ev (s j)))
  have mul a b w : x (ev a) (x (ev b) w) = x (ev (a * b)) w := by rw [map_mul, map_mul]; rfl
  have small : ⨅ s : ℕ → 𝒮, length 𝒱 (S (s · |>.1)) K ≠ ⊤ := fin.elim fun s l => ne_top_of_le_ne_top l (iInf_le _ s)
  refine closed (le_iSup₂ (f := fun U (_ : length 𝒱 U T = 0) => U) ((𝒱.R ∙ x k v).map (x (ev σ))) ?_ ⟨_, Submodule.mem_span_singleton_self _, rfl⟩)
  refine ((length 𝒱).map_left ..).trans (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε pos => ?_) bot_le)
  obtain ⟨s, near⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right small pos.ne')
  obtain ⟨Q, count, lies⟩ := Sheet.exists_sites (Set.countable_singleton k)
  obtain ⟨J, -, off⟩ := exists_avoiding (count.preimage TestsBoundedBy.even.injective) (Set.subset_univ _) fun c => sites_large c
  obtain ⟨γ, moved⟩ := exists_move_eq J fun j => (s j).1
  obtain ⟨_, ⟨θ, rfl⟩, -, conj⟩ := Serves.out (K := C) γ ∅ (fun j => (s j).1) Set.countable_empty (by simp)
  have fresh j : Commute (ev (γ • (s j).1)) k := by
    obtain ⟨B, a, b, c⟩ := lies_move J (Nominal.lies fun j => (s j).1)
    rw [moved] at c
    have l : Lies (J '' .univ) (γ • (s j).1) := ⟨B, a, b, fun g m => congrFun (c g m) j⟩
    exact ((lies_move TestsBoundedBy.even l).apart (lies k rfl) (Set.disjoint_left.2 (by rintro _ ⟨_, ⟨t, -, rfl⟩, rfl⟩; exact off t))).commute
  let u := Units.map (emb C F).toRingHom.toMonoidHom θ
  have inside : S (fun j => γ • (s j).1) ≤ (S (s · |>.1)).comap (x (ev u⁻¹.1)) := fun w i => ⟨const θ⁻¹.1 B (by simp) i.1, (Submodule.mem_iInf _).2 fun j => by
    rw [Submodule.mem_comap, mul, ← (SemiconjBy.units_inv_symm_left (a := u) (conj j)).eq, ← mul]; exact const θ⁻¹.1 T (by simp) ((Submodule.mem_iInf _).1 i.2 j)⟩
  have short := (((length 𝒱).mono inside (Y := K) (Y' := K.comap (x (ev u⁻¹.1))) fun w i => by
    simpa only [mul, u.mul_inv, map_one, Module.End.one_apply] using show x (ev u.1) (x (ev u⁻¹.1) w) ∈ K from const θ.1 K (by simp) i).trans ((length 𝒱).comap_le (x (ev u⁻¹.1)) _ K)).trans near.le
  rw [length_split (le σ m)] at short
  let t : ℕ → 𝒮 := Nat.rec ⟨σ, m⟩ fun j _ => ⟨_, copy γ _ (s j).2⟩
  have more : S (t · |>.1) ≤ S (fun j => γ • (s j).1) ⊓ T.comap (x (ev σ)) := le_inf (inf_le_inf_left _ (le_iInf fun j => iInf_le _ (j + 1))) (inf_le_right.trans (iInf_le _ 0))
  refine ENNReal.le_of_add_le_add_left small (short.trans' (add_le_add (iInf_le_of_le t ((length 𝒱).mono_left more)) ((length 𝒱).mono_left ?_)))
  exact (Submodule.span_singleton_le_iff_mem ..).2 ⟨mem, (Submodule.mem_iInf _).2 fun j =>
    (congrArg (· ∈ T) (LinearMap.congr_fun ((fresh j).map x) v)).mpr (keeps (h _ (copy γ _ (s j).2)))⟩

variable {P J ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)}
  {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t : ℝ} {h : (convex P).Convex}
local notation "𝔤" => ParametrisedFamilies.gauge _

namespace ScaledKernel
variable (f : ScaledKernel κ t) {A : MatrixSequenceModule X} {p : κ.S.Rule} {U V : Submodule A.R (f.AmbientQuotient A p)}

def Holds (U : Submodule A.R (f.AmbientQuotient A p)) : Prop := ∀ c ∈ secs X 0, ∀ k, U ≤ U.comap (Submodule.mapQ _ _ ((f.scene A).T.act (κ.S.x c)) k)

variable {f}

theorem Holds.closure (k : f.Holds U) : f.Holds ((𝔤).closure U) := fun c m l => closure_keeps _ (k c m l)

theorem Holds.inf (a : f.Holds U) (b : f.Holds V) : f.Holds (U ⊓ V) := fun c m l => inf_le_inf (a c m l) (b c m l)

theorem Holds.iInf {U : ι → Submodule A.R (f.AmbientQuotient A p)} (k : ∀ i, f.Holds (U i)) : f.Holds (⨅ i, U i) := fun c m l =>
  (iInf_mono (k · c m l)).trans (Submodule.comap_iInf ..).ge

theorem Holds.iSup {U : ι → Submodule A.R (f.AmbientQuotient A p)} (k : ∀ i, f.Holds (U i)) : f.Holds (⨆ i, U i) := fun c m l =>
  iSup_le fun i => (k i c m l).trans (Submodule.comap_mono (le_iSup U i))

theorem holds_row (D Z) : f.Holds (f.row A p D Z) := by
  rintro c m l _ ⟨v, x, rfl⟩
  exact ⟨_, zero_add D ▸ (f.scene A).T.map_lat m D Z ⟨v, x, rfl⟩, rfl⟩

variable (on : p.RuleLiesOnSites (.range TestsBoundedBy.odd))
include on

theorem Holds.map (k : f.Holds U) {D s} (mem : s ∈ secs X D) (central : ∀ c, Commute s c) : f.Holds (U.map (f.act A p s)) := by
  rintro c m l _ ⟨v, x, rfl⟩
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
  have centre : f.φ s ∈ Subring.center _ := Subring.mem_center_iff.2 (f.flows.onto.forall.2 fun c => ((central c).map f.φ).symm)
  rw [f.act_mk on mem]
  refine ⟨_, k c m l x, (f.act_mk on mem _).trans (congrArg (Submodule.mkQ _) ?_)⟩
  change κ.S.x _ • κ.S.x c • v = κ.S.x c • κ.S.x _ • v
  rw [show f.zone.hom s = f.φ s by simp [Zone.of, QuaternionForms.move, smul_center centre], smul_smul, smul_smul, ← map_mul, ← map_mul, Subring.mem_center_iff.1 centre c]

theorem Holds.within (k : f.Holds U) (outer : f.Holds V) {a : Deg h} (fin : ∃ x : ℕ → secs X a, 𝔤 (V ⊓ ⨅ j, ((𝔤).closure U).comap (f.act A p (x j))) ⊥ ≠ ∞) :
    f.Holds (V ⊓ sat (f.act A p) ((𝔤).closure U) a) := fun c m l v x => by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
  let Q := (f.scene A).T; let π := (Q.whole p.ker).mkQ; let 𝒱 : FormsAsCovers.Bound.Flat.Values := ⟨A.R⟩
  have ker {D s} (m : s ∈ secs X D) : Q.whole p.ker ≤ (Q.whole p.ker).comap (Q.act (κ.S.x (ev s))) :=
    Q.whole_keeps ((off on).keeps (Pairing.x_mem (Seeds.mem_all (smul_mem_sections₃ _ m))) (κ.S.x.lies_iff.2 (lies_range _ s)))
  refine ⟨outer c m l x.1, mem_sat.2 fun s o => Set.mem_of_eq_of_mem (s := (𝔤).closure U) (f.act_mk (A := A) on o (Q.act (κ.S.x c) v)) ?_⟩
  refine keeps_within (C := X.self.C) (𝒱 := 𝒱) (𝒮 := secs X (t • a.1)) ((Module.toModuleEnd A.R Q.A).comp κ.S.x.toRingHom) (T := ((𝔤).closure U).comap π) (K := Q.whole p.ker)
    (B := V.comap π) (fun γ _ => smul_mem_sections₃ γ) ((Gauge.le_closure_iff _).2 ?_ |> Submodule.map_le_iff_le_comap.1) (fun s m => (ker m).trans (Submodule.comap_mono (Submodule.le_comap_mkQ ..))) ?_
    (fun a => ?_) (k := c) (fun _ x => k.closure c m l x) (outer c m l x.1) (f.flows.onto.forall.2 fun s m => ?_) _ (f.flows.secs.2 o)
  · rw [← Gauge.closure_right, Gauge.map_left, ← length_eq (𝒱 := 𝒱), Gauge.closure_left, Gauge.self]
  · obtain ⟨x, fin⟩ := fin
    refine ⟨fun j => ⟨_, f.flows.secs.2 (x j).2⟩, ne_top_of_le_ne_top fin ((length_eq (𝒱 := 𝒱) ..).trans_le ((Gauge.mono _ (fun w m => ?_) (Submodule.ker_mkQ _).le).trans (Gauge.comap_le _ π _ ⊥)))⟩
    exact ⟨m.1, (Submodule.mem_iInf _).2 fun j => Set.mem_of_eq_of_mem (s := (𝔤).closure U) (f.act_mk on (x j).2 w) ((Submodule.mem_iInf _).1 m.2 j)⟩
  · have zero : emb X.self.C X.self.Fn a ∈ secs X 0 := emb_const_mem_secs a le_rfl
    simp only [List.forall_mem_cons]
    exact ⟨fun _ x => k.closure _ (smul_mem_sections₃ _ zero) (ker zero) x, ker zero, fun _ x => outer _ (smul_mem_sections₃ _ zero) (ker zero) x, nofun⟩
  exact Set.mem_of_eq_of_mem (s := (𝔤).closure U) (f.act_mk on (f.flows.secs.1 m) v).symm (mem_sat.1 x.2 s (f.flows.secs.1 m))

theorem Holds.sat (k : f.Holds U) (outer : f.Holds V) (fin : 𝔤 V ⊥ ≠ ∞) (a : Deg h) : f.Holds (V ⊓ Subquotient₃.sat (f.act A p) ((𝔤).closure U) a) :=
  k.within on outer ⟨0, ne_top_of_le_ne_top fin (Gauge.mono_left _ inf_le_left)⟩

theorem Holds.early (k : f.Holds U) (large : IsLarge h.1) (fin : 𝔤 U ⊥ ≠ ∞) (a : Deg h) : f.Holds (early (f.act A p) U a) := by
  have each n : ∃ V, f.Holds V ∧ beyondRow h (f.act A p) U n = (𝔤).closure V := by
    obtain ⟨mem, central, -⟩ := (exists_skoda (X := X) (g := (convex P).polar h) .polar).choose_spec
    exact n.rec ⟨U, k, rfl⟩ fun _ ⟨_, k, e⟩ => ⟨_, .iSup fun i => Holds.map on (e ▸ k.closure) (mem i) (central i), rfl⟩
  choose V holds eq using each
  obtain ⟨n, am⟩ := exists_ample X a
  have short := ENNReal.mul_ne_top (a := d + 1) (by simp) (eq n ▸ finite_beyond (h := h) (u := f.act A p) fin n)
  obtain ⟨x, small⟩ := exists_joint (T := (𝔤).closure (V n)) (f.action on) am large
  have last := (holds n).within on (V := ⊤) (fun _ _ _ => le_top) ⟨(x <| Fin.ofNat _ ·), ne_top_of_le_ne_top short
    ((Gauge.mono_left _ (le_iInf fun i => inf_le_right.trans (iInf_le_of_le i.1 (by simp)))).trans small)⟩
  rw [top_inf_eq] at last
  rw [Subquotient₃.early, ← inf_of_le_right (iInf_le (fun n => Subquotient₃.sat (f.act A p) (beyondRow h (f.act A p) U n) (a + n • (convex P).polar h)) n), inf_iInf]
  simp only [eq]
  exact .iInf fun j => (holds j).sat on last (ne_top_of_le_ne_top short (len_sat (f.action on) am large)) _

theorem holds_sub {L : Last (f.AmbientQuotient A p) J X h ⟨A.R⟩} (act : L.u = f.act A p) (last : ∀ j, ∃ U, f.Holds U ∧ L.T j = (𝔤).closure U) (n j a) : f.Holds ((L.sub n j).row a) := by
  choose U holds eq using last
  have outer := Holds.early on (eq true ▸ (holds true).closure) L.large L.finite (n • (convex P).polar h - a)
  have fin := finite_early (f.action on) L.large L.finite (n • (convex P).polar h - a)
  change f.Holds (_ ⊓ L.row n j a)
  rw [Last.row, act, ← iInf_option_elim, inf_iInf]
  refine .iInf fun y => ?_
  cases y <;> dsimp only [Option.elim]
  · nth_rw 1 [show sat _ (L.T j) = sat _ _ from congrArg _ (eq j)]; exact (holds j).sat on outer fin _
  rw [eq false]; exact (holds false).sat on outer fin _

end ScaledKernel

end FormsAsCovers.Summit.Far.Subquotient₃
