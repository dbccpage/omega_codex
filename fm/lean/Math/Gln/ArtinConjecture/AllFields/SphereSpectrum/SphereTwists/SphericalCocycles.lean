import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.NormalCovering
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.Products
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.ExtVanishing
import Gln.ArtinConjecture.AllFields.Chains.Index
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Function
namespace ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
open Ch
open ArtinSoluble.Z.K (map_cob cob_congr cob_zero cob_sub)
variable {p m n : ℕ} [Fact p.Prime] {N Γ Γ' G V W A A' B C D : Type} [Group N] [Group Γ] [Group Γ'] [Group G] [AddCommGroup A] [Module (ZMod p) A]
  [AddCommGroup A'] [Module (ZMod p) A'] [AddCommGroup B] [Module (ZMod p) B] [AddCommGroup C] [Module (ZMod p) C] [AddCommGroup D] [Module (ZMod p) D]

variable (p Γ A) in
abbrev ModPRepresentation := Representation (ZMod p) Γ A

variable (p) in
def line {R : Type} [CommRing R] [Algebra (ZMod p) R] (χ : Γ →* R) : ModPRepresentation p Γ R := (Algebra.lmul (ZMod p) R).toMonoidHom.comp χ

@[simp] theorem line_apply {R : Type} [CommRing R] [Algebra (ZMod p) R] (χ : Γ →* R) (γ a) : line p χ γ a = χ γ * a := rfl

def tws (χ : Γ →* ZMod p) (ρ : ModPRepresentation p Γ A) : ModPRepresentation p Γ A := ⟨⟨fun γ => χ γ • ρ γ, by simp⟩, fun _ _ => by simp only [map_mul, smul_mul_smul_comm]⟩

@[simp] theorem twistedRepresentation_apply₂ (χ) (ρ : ModPRepresentation p Γ A) (γ a) : tws χ ρ γ a = χ γ • ρ γ a := rfl

abbrev cst (act : Γ → V → V) (ρ : ModPRepresentation p Γ A) : Sys (ZMod p) Γ V A := ⟨act, fun γ => ρ γ, fun _ => ⊤, fun _ => ⊥⟩
abbrev bar (ρ : ModPRepresentation p Γ A) : Sys (ZMod p) Γ Γ A := cst (· * ·) ρ

theorem cst_valid {act : Γ → V → V} (ρ : ModPRepresentation p Γ A) (one : ∀ i, act 1 i = i) (mul : ∀ γ δ i, act (γ * δ) i = act γ (act δ i))
    (free : ∀ γ i, act γ i = i → γ = 1) : (cst act ρ).Valid :=
  ⟨one, mul, free, fun γ => (ρ γ).isLinear, by simp, by simp, by simp, by simp, by simp, by simp⟩

theorem bar_valid (ρ : ModPRepresentation p Γ A) : (bar ρ).Valid := cst_valid ρ one_mul mul_assoc (by simp)

def cut (n : ℕ) (c : List V → A → B) (s : List V) (a : A) : B := if s.length = n + 1 then c s a else 0

structure Coc (Φ : Sys (ZMod p) Γ V A) (σ : ModPRepresentation p Γ B) (n : ℕ) (c : List V → A → B) : Prop where
  valid : Φ.Valid
  add : ∀ s, s.length = n + 1 → ∀ a ∈ Φ.sub s, ∀ b ∈ Φ.sub s, c s (a + b) = c s a + c s b
  null : ∀ s, s.length = n + 1 → ∀ a ∈ Φ.sub s, a ∈ Φ.null s → c s a = 0
  nat : ∀ γ s, s.length = n + 1 → ∀ a ∈ Φ.sub s, c (s.map (Φ.act γ)) (Φ.ρ γ a) = σ γ (c s a)
  closed : ∀ s, s.length = n + 2 → ∀ a ∈ Φ.sub s, cob (c · a) s = 0

abbrev Tr (Φ : Sys (ZMod p) Γ V A) (n : ℕ) (c : List V → A → B) : Prop := Φ.IsTrace n (cut n c) ⊤

def IsNotCoboundary (Φ : Sys (ZMod p) Γ V A) (n : ℕ) (c : List V → A → B) : Prop := ∀ b, Φ.IsCo b → ¬ ∀ s, ∀ a ∈ Φ.sub s, cob (b · a) s = cut n c s a

variable {Φ : Sys (ZMod p) Γ V A} {Ψ : Sys (ZMod p) Γ' W A'} {ρ : ModPRepresentation p Γ A} {σ : ModPRepresentation p Γ B} {τ : ModPRepresentation p Γ C} {c : List V → A → B} {c' : List V → A → C}

theorem isCo_congr {η} (h : Φ.IsCo c) (nil : ∀ a, η [] a = 0) (e : ∀ s, ∀ a ∈ Φ.sub s, η s a = c s a) : Φ.IsCo η ∧ Φ.desc η = Φ.desc c := by
  have co : Φ.IsCo η := ⟨nil, fun s => linOn_of_add fun a x b y => by rw [e _ _ x, e _ _ y, e _ _ (add_mem x y), (h.lin s).add a x b y],
    fun s a m z => (e s a m).trans (h.3 s a m z), fun γ s a x y => by rw [e _ _ x, e _ _ y, h.4 γ s a x y]⟩
  exact ⟨co, Sys.hom_ext fun s _ a m => by rw [co.desc_of m, h.desc_of m, e s a m]⟩

theorem Tr.of_trace (h : Φ.IsTrace n c ⊤) (v : Φ.Valid) : Tr Φ n c := by
  obtain ⟨co, e⟩ := isCo_congr (η := cut n c) h.1 (by simp [cut]) fun s a m => ite_eq_left_iff.2 fun l => (h.deg s l a m).symm
  exact ⟨co, fun _ l _ _ => if_neg l, by simp, fun s a m => by rw [← co.desc_d v m, e, h.desc_d v m, h.closed s a m], e ▸ h.inj, e ▸ h.surj⟩

theorem desc_d_eq (h : Φ.IsCo c) (v : Φ.Valid) (cl : ∀ s, ∀ a ∈ Φ.sub s, cob (c · a) s = 0) (x) : Φ.desc c (d x) = 0 :=
  LinearMap.congr_fun (Sys.hom_ext (f := Φ.desc c ∘ₗ Φ.D) (g := 0) fun s _ a m => (h.desc_d v m).trans (cl s a m)) x

theorem desc_map {r π f} {η : List W → A' → C} (k : Ψ.IsMap Φ r π f) (h : Φ.IsCo c) (h' : Ψ.IsCo η) (φ : C →ₗ[ZMod p] B)
    (e : ∀ s, ∀ a ∈ Ψ.sub s, c (s.map π) (f a) = φ (η s a)) (x) : Φ.desc c (Ψ.map Φ π f x) = φ (Ψ.desc η x) :=
  LinearMap.congr_fun (Sys.hom_ext (f := Φ.desc c ∘ₗ Ψ.map Φ π f) (g := φ ∘ₗ Ψ.desc η) fun s n a m => by
    simp [k.map_of m, h.desc_of (k.sub s n a m), h'.desc_of m, e s a m]) x

theorem Tr.qis {r π f} (h : Tr Φ n c) (k : Ψ.IsMap Φ r π f) (v : Φ.Valid) (w : Ψ.Valid) (h' : Tr Ψ n fun s a => c (s.map π) (f a)) :
    IsQuasiIsomorphism (Ψ.map Φ π f) := by
  have e := desc_map k h.1 h'.1 .id (by simp [cut])
  refine ⟨fun x y cl b => h'.inj x cl ((e x).symm.trans (b ▸ desc_d_eq h.1 v h.closed y)), fun y cl => ?_⟩
  obtain ⟨x, x1, x2⟩ := h'.surj (Φ.desc (cut n c) y) trivial
  obtain ⟨z, hz⟩ := h.inj (Ψ.map Φ π f x - y) (by simp [(k.isHom w v).comm, x1, cl]) (by simp [e, x2])
  exact ⟨x, z, x1, by simp [hz]⟩

theorem exists_comp (f : A →ₗ[ZMod p] B) (g : A →ₗ[ZMod p] C) (h : ∀ x, f x = 0 → g x = 0) : ∃ φ : B →ₗ[ZMod p] C, ∀ x, φ (f x) = g x := by
  obtain ⟨l, e⟩ := (f.ker.liftQ f le_rfl).exists_leftInverse_of_injective (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  exact ⟨f.ker.liftQ g h ∘ₗ l, fun x => congrArg (f.ker.liftQ g h) (LinearMap.congr_fun e (f.ker.mkQ x))⟩

theorem nz_iff (h : Φ.IsCo (cut n c)) (v : Φ.Valid) : IsNotCoboundary Φ n c ↔ ∃ x, d x = 0 ∧ Φ.desc (cut n c) x ≠ 0 := by
  refine ⟨fun nz => ?_, fun ⟨x, cl, ne⟩ b co e => ne ?_⟩
  · by_contra! k
    obtain ⟨φ, e⟩ := exists_comp Φ.D _ k
    refine nz (fun s a => φ (Φ.of s a)) ⟨by simp, fun s => linOn_of_add fun a x b y => by rw [(Φ.isCo_of.lin s).add a x b y, map_add],
      fun _ _ _ z => by simp [Sys.of_null z], fun γ _ _ m _ => by rw [v.of_act γ m]⟩ fun s a m => ?_
    rw [← map_cob, ← v.d_of m, ← h.desc_of m]; exact e _
  · rw [Sys.hom_ext (f := Φ.desc (cut n c)) (g := Φ.desc b ∘ₗ Φ.D) fun s _ a m => by simp [h.desc_of m, co.desc_d v m, e s a m]]
    simp [cl]

theorem IsNotCoboundary.mono {ι : N → Γ} {Δ : Subgroup Γ} (h : IsNotCoboundary (Φ.res ι) n c) (le : ∀ x, ι x ∈ Δ) : IsNotCoboundary (Φ.res Δ.subtype) n c :=
  fun b co => h b ⟨co.1, co.2, co.3, fun x => co.4 ⟨_, le x⟩⟩

namespace Coc
variable (h : Coc Φ σ n c) {Δ : Subgroup Γ}
include h

theorem isCo (ι : N → Γ) (fix : ∀ x b, σ (ι x) b = b) : (Φ.res ι).IsCo (cut n c) := by
  refine ⟨by simp [cut], fun s => linOn_of_add ?_, fun s a m z => ite_eq_right_iff.2 fun l => h.null s l a m z, fun γ s a m _ => ?_⟩ <;>
    simp only [cut, List.length_map] <;> split_ifs with l
  exacts [h.add s l, by simp, (h.nat _ s l a m).trans (fix _ _), rfl]

theorem cut_closed (s a) (m : a ∈ Φ.sub s) : cob (cut n c · a) s = 0 := by
  by_cases l : s.length = n + 2
  exacts [(cob_congr fun t _ k => if_pos (by omega)).trans (h.closed s l a m), (cob_congr fun t _ k => if_neg (by omega)).trans cob_zero]

theorem map (φ : B →ₗ[ZMod p] C) (e : ∀ γ b, φ (σ γ b) = τ γ (φ b)) : Coc Φ τ n fun s a => φ (c s a) :=
  ⟨h.1, fun s l a x b y => by rw [h.add s l a x b y, map_add], fun s l a m z => by simp [h.null s l a m z],
    fun γ s l a m => by rw [h.nat γ s l a m, e], fun s l a m => by rw [← map_cob, h.closed s l a m, map_zero]⟩

theorem sub {c'} (k : Coc Φ σ n c') : Coc Φ σ n fun s a => c s a - c' s a :=
  ⟨h.1, fun s l a x b y => by rw [h.add s l a x b y, k.add s l a x b y]; abel, fun s l a m z => by simp [h.null s l a m z, k.null s l a m z],
    fun γ s l a m => by rw [h.nat γ s l a m, k.nat γ s l a m, map_sub], fun s l a m => by rw [cob_sub, h.closed s l a m, k.closed s l a m, sub_self]⟩

theorem factor [nm : Δ.Normal] (tr : Tr (Φ.res Δ.subtype) n c) (k : Coc Φ τ m c') (fix : ∀ (x : Δ) b, τ x b = b) :
    ∃ φ : B →ₗ[ZMod p] C, (∀ γ b, φ (σ γ b) = τ γ (φ b)) ∧ (IsNotCoboundary (Φ.res Δ.subtype) m c' → m = n ∧ φ ≠ 0) ∧
      ∀ x, d x = 0 → φ ((Φ.res Δ.subtype).desc (cut n c) x) = (Φ.res Δ.subtype).desc (cut m c') x := by
  have v := h.1.res Δ.subtype Δ.subtype_injective
  have co := k.isCo Δ.subtype fix
  obtain ⟨φ, e⟩ := exists_comp ((Φ.res Δ.subtype).desc (cut n c) ∘ₗ (Φ.res Δ.subtype).D.ker.subtype)
    ((Φ.res Δ.subtype).desc (cut m c') ∘ₗ Submodule.subtype _) fun ⟨x, cl⟩ z => by
      obtain ⟨y, rfl⟩ := tr.inj x cl z; exact desc_d_eq co v k.cut_closed y
  replace e (x) (cl : d x = 0) : φ ((Φ.res Δ.subtype).desc (cut n c) x) = (Φ.res Δ.subtype).desc (cut m c') x := e ⟨x, cl⟩
  refine ⟨φ, fun γ b => ?_, fun nz => ?_, e⟩
  · obtain ⟨x, cl, rfl⟩ := tr.surj b trivial
    have mp : (Φ.res Δ.subtype).IsMap (Φ.res Δ.subtype) (fun x => ⟨_, nm.1 _ x.2 γ⟩) (Φ.act γ) (Φ.ρ γ) :=
      ⟨by simp [← h.1.act_mul], fun _ _ => linOn_of_add fun _ _ _ _ => (h.1.lin γ).1 _ _, by simp [← h.1.ρ_mul], fun s _ => h.1.sub_act γ s,
        fun s _ a _ => h.1.null_act γ s a⟩
    rw [e x cl, ← desc_map mp tr.1 tr.1 (σ γ), ← desc_map mp co co (τ γ), e _ (by rw [(mp.isHom v v).comm, cl, map_zero])]
    all_goals intro s a m; simp only [cut, List.length_map]; split_ifs with l
    exacts [k.nat γ s l a m, by simp, h.nat γ s l a m, by simp]
  · obtain ⟨x, cl, ne⟩ := (nz_iff co v).1 nz
    refine ⟨by_contra fun mn => ne ?_, fun z => ne (by rw [← e x cl, z]; rfl)⟩
    have dg := v.isDifferentialGraded₂
    have this (x) : (Φ.res Δ.subtype).desc (cut n c) (dg.part m x) = 0 ∧
        (Φ.res Δ.subtype).desc (cut m c') (dg.part m x) = (Φ.res Δ.subtype).desc (cut m c') x := by
      induction x using Sys.Ch.ind with
      | add x y a b => simp only [map_add, a, b, add_zero, and_self]
      | of s a ma =>
        rw [dg.part_apply m (Sys.of_mem (n := s.length - 1) (by simp))]
        split_ifs
        exacts [⟨(tr.desc_of ma).trans (if_neg (by omega)), rfl⟩, ⟨map_zero _, by rw [co.desc_of ma, cut, if_neg (by omega), map_zero]⟩]
    rw [← (this x).2, ← e _ (by rw [dg.d_part, cl, map_zero]), (this x).1, map_zero]

end Coc

variable [Mean p A] [Mean p A'] [Mean p B] [Mean p C] [Mean p D]

def ActsByMeans (ρ : ModPRepresentation p Γ A) : Prop := ∀ γ, IsMean p (ρ γ)

theorem ActsByMeans.line (χ : Γ →* ZMod p) : ActsByMeans (line p χ) := fun _ => IsMean₂.mul.right _
theorem ActsByMeans.tws (h : ActsByMeans ρ) (χ) : ActsByMeans (tws χ ρ) := fun γ => (IsMean₂.smul.right (χ γ)).comp (h γ)
theorem ActsByMeans.cst (h : ActsByMeans ρ) {act : Γ → V → V} (v : (cst act ρ).Valid) : (cst act ρ).HasMeans p := ⟨v, h, fun _ _ => .bot ⟨fun _ _ => trivial⟩ fun _ _ => .rfl⟩
theorem ActsByMeans.bar (h : ActsByMeans ρ) : (bar ρ).HasMeans p := h.cst (bar_valid ρ)

theorem isMean_of_line (φ : ZMod p →ₗ[ZMod p] B) : IsMean p φ := by
  convert IsMean₂.smul.left (p := p) (φ 1) using 1; ext x; rw [← map_smul, smul_eq_mul, mul_one]

theorem Coc.fam (h : Coc Φ σ n c) (v : Φ.HasMeans p) : v.fam.IsCocycle (.ofRep σ) n fun _ => c := ⟨⟨fun _ => h.add, fun _ => h.null, h.nat⟩, fun _ => h.closed⟩

theorem ext_ker {q : Γ →* G} (su : Surjective q) : IsGrpExt q.ker.subtype q := ⟨q.ker.subtype_injective, by simp, su⟩

variable [StableData p] [Stable p] {L M : Pic p Γ}

structure Sp (Φ : Sys (ZMod p) Γ V A) (σ : ModPRepresentation p Γ B) (L : Pic p Γ) (n : ℕ) (c : List V → A → B) : Prop where
  src : Φ.HasMeans p
  tgt : ActsByMeans σ
  sph : src.fam.Spherical (.ofRep σ tgt) L n fun _ => c

abbrev Sp₀ (ρ : ModPRepresentation p Γ A) (σ : ModPRepresentation p Γ B) (L : Pic p Γ) (φ : A → B) : Prop := Sp (bar ρ) σ L 0 fun _ => φ

theorem sp₀_iff (a : ActsByMeans ρ) (b : ActsByMeans σ) {φ} : Sp₀ ρ σ L φ ↔ Sph (.id _) (MeanDiagram.ofRep ρ a).lift (L • (MeanDiagram.ofRep σ b).lift) 0 fun _ => φ :=
  Iff.trans ⟨(·.3), (⟨a.bar, b, ·⟩)⟩ (Fam.spherical_zero_iff (T := .smul Γ Γ) (X := .ofRep ρ a) (Y := .ofRep σ b))

namespace Sp
variable (h : Sp Φ σ L n c)
include h

theorem isCocycle_of_spherical : Coc Φ σ n c := ⟨h.1.1, h.3.add default, h.3.null default, fun γ => h.3.nat (i := default) (j := default) γ, h.3.closed default⟩

theorem cast (e : L = M) : Sp Φ σ M n c := e ▸ h

theorem congr {c'} (e : ∀ s, s.length = n + 1 → ∀ a ∈ Φ.sub s, c s a = c' s a) : Sp Φ σ L n c' := ⟨h.1, h.2, h.3.congr fun _ => e⟩

theorem map (t : ActsByMeans τ) (φ : B →ₗ[ZMod p] C) (me : IsMean p φ) (e : ∀ γ b, φ (σ γ b) = τ γ (φ b)) : Sp Φ τ L n fun s a => φ (c s a) :=
  ⟨h.1, t, h.3.map (Y := .ofRep τ t) (fun _ => φ) (fun _ => φ.map_add) e fun _ => me⟩

theorem pull (w : Ψ.HasMeans p) (r : Γ' →* Γ) {π f} (k : Ψ.IsMap Φ r π f) (me : IsMean p f) :
    Sp Ψ (σ.comp r) (Pic.comap r L) n fun s a => c (s.map π) (f a) :=
  ⟨w, fun _ => h.2 _, h.3.pull (k.famHom w h.1 fun _ _ x _ => by simp [me x])⟩

theorem comp {c'} (k : Sp (bar σ) τ M m c') (π : V → Γ) (e : ∀ γ x, π (Φ.act γ x) = γ * π x) :
    Sp Φ τ (L * M) (m + n) (cup n (fun s => c' (s.map π)) c) := ⟨h.1, k.2, h.3.comp (T := .smul Γ Γ) k.3 π e⟩

theorem post {φ} (k : Sp₀ σ τ M φ) : Sp Φ τ (L * M) n fun s a => φ (c s a) := ⟨h.1, k.2, h.3.post ((sp₀_iff h.2 k.2).1 k)⟩

theorem of_cycles {Δ : Subgroup Γ} [Δ.Normal] (tr : Tr (Φ.res Δ.subtype) n c') {η} (k : Coc Φ σ n η) (fix : ∀ (x : Δ) b, σ x b = b)
    (e : ∀ x, d x = 0 → (Φ.res Δ.subtype).desc (cut n η) x = (Φ.res Δ.subtype).desc (cut n c) x) : Sp Φ σ L n η := by
  have v := k.1.res Δ.subtype Δ.subtype_injective
  have df := k.sub h.isCocycle_of_spherical
  have z (x) (cl : d x = 0) : (Φ.res Δ.subtype).desc (cut n fun s a => η s a - c s a) x = 0 := by
    rw [← sub_eq_zero.2 (e x cl), ← LinearMap.sub_apply]
    refine LinearMap.congr_fun (Sys.hom_ext fun s _ a m => ?_) x
    rw [LinearMap.sub_apply, (df.isCo Δ.subtype fix).desc_of m, (k.isCo Δ.subtype fix).desc_of m, (h.isCocycle_of_spherical.isCo Δ.subtype fix).desc_of m]
    unfold cut; split_ifs <;> simp
  cases n with
  | zero =>
    refine h.congr fun s l a m => (sub_eq_zero.1 ?_).symm
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 l
    exact ((df.isCo Δ.subtype fix).desc_of m).symm.trans (z _ ((v.d_of m).trans (by simp [ArtinSoluble.Z.K.cob_cons])))
  | succ g =>
    obtain ⟨b, b1, b2⟩ := Sys.IsCocycle.rigid (Φ := Φ) (σ := σ) (S := ⊤) (g := g) (c := fun s a => η s a - c s a) (by simp)
      ⟨⟨fun _ _ => rfl, fun t l => linOn_of_add (df.add t l), df.nat, by simp, fun s t le l a m z =>
        df.null t l a (k.1.sub_anti (by grind) le m) (k.1.null_anti (by grind) le z)⟩, fun s t le l a m => df.closed t l a (k.1.sub_anti (by grind) le m)⟩
      k.1 (fun _ _ => inferInstance) Δ (fun γ m b _ => fix ⟨γ, m⟩ b)
      (fun n le x m cl => tr.inj x cl (AddSubgroup.mem_bot.1 (Sys.mem_of_deg _ (fun s a m l => (tr.desc_of m).trans (if_neg (by omega))) m))) z
    exact ⟨h.1, h.2, h.3.of_cob (b := fun _ => b) ⟨fun _ s l => (b1.lin s l).add, fun _ s => b1.null s s (by simp), b1.eqv⟩ fun _ => b2⟩

end Sp

theorem Sp.pre {c φ} (h : Sp (bar σ) τ M n c) (k : Sp₀ ρ σ L φ) : Sp (bar ρ) τ (L * M) n fun s a => c s (φ a) :=
  (Sp.comp k h id fun _ _ => rfl).congr (by simp [cup])

omit [StableData p] [Stable p] [Mean p A] [Mean p A'] in
theorem cst_isMap {act : Γ' → W → W} {ρ : ModPRepresentation p Γ' A'} {r : Γ' → Γ} (π : W → V) (f : A' →ₗ[ZMod p] A) (hπ : ∀ γ i, π (act γ i) = Φ.act (r γ) (π i))
    (hf : ∀ γ a, f (ρ γ a) = Φ.ρ (r γ) (f a)) (sub : ∀ s a, f a ∈ Φ.sub s := by exact fun _ _ => trivial) : (cst act ρ).IsMap Φ r π f :=
  ⟨hπ, fun _ _ => linOn_of_add (by simp), fun γ _ _ a _ => hf γ a, fun _ _ _ _ => sub _ _, by simp⟩

theorem Sp.comap {c} (h : Sp (bar ρ) σ L n c) (r : Γ' →* Γ) {ρ' : ModPRepresentation p Γ' A'} (w : ActsByMeans ρ') (f : A' →ₗ[ZMod p] A) (me : IsMean p f)
    (e : ∀ γ a, f (ρ' γ a) = ρ (r γ) (f a)) : Sp (bar ρ') (σ.comp r) (Pic.comap r L) n fun s a => c (s.map r) (f a) :=
  h.pull w.bar r (cst_isMap r f r.map_mul e) me

theorem Sp.res {c} (h : Sp (bar ρ) σ L n c) (r : Γ' →* Γ) : Sp (bar (ρ.comp r)) (σ.comp r) (Pic.comap r L) n fun s => c (s.map r) :=
  h.comap r (ρ' := ρ.comp r) (fun _ => h.1.2 _) .id .id fun _ _ => rfl

theorem Sp.tensor {c η} {ρ' : ModPRepresentation p Γ A'} {σ' : ModPRepresentation p Γ D} (h : Sp (bar ρ) σ L n c) (t : ActsByMeans τ) (r : ActsByMeans ρ') (s : ActsByMeans σ') (μ : C →ₗ[ZMod p] A →ₗ[ZMod p] A')
    (ν : C →ₗ[ZMod p] B →ₗ[ZMod p] D) (tp : IsTensorProduct μ) (mμ : IsMean₂ p fun a b => μ a b) (mν : IsMean₂ p fun a b => ν a b)
    (eμ : ∀ γ a b, ρ' γ (μ a b) = μ (τ γ a) (ρ γ b)) (eν : ∀ γ a b, σ' γ (ν a b) = ν (τ γ a) (σ γ b))
    (add : ∀ s : List Γ, s.length = n + 1 → ∀ a b, (η : List Γ → A' → D) s (a + b) = η s a + η s b) 
    (e : ∀ s, s.length = n + 1 → ∀ a b, η s (μ a b) = ν a (c s b)) : Sp (bar ρ') σ' L n η := by
  have one : Sp₀ τ τ 1 id := (sp₀_iff t t).2 (by rw [one_smul]; exact sph_id _)
  obtain ⟨k, k1, k2⟩ := Fam.IsProd.exists_cup (F := r.bar.fam) (F₁ := one.1.fam) (F₂ := h.1.fam) (π₁ := id) (π₂ := id) (μ := fun _ => μ) (U := .ofRep σ' s)
    ⟨fun _ _ => rfl, fun _ _ => rfl, eμ, fun _ => mμ, fun _ _ _ => .top tp (.inl rfl)⟩ one.3 h.3 (fun _ => ν) eν fun _ => mν
  rw [zero_add] at k1 k2; rw [one_mul] at k1
  refine ⟨r.bar, s, k1.congr fun j s l a _ => ?_⟩
  have this (a b) : k j s (μ a b) = η s (μ a b) := by simpa [e s l] using k2 j s l a trivial b trivial
  exact tp.inductionOn (motive := fun a => k j s a = η s a) a this fun a b x y => by
    rw [k1.add j s l a trivial b trivial, add s l, x, y]

theorem Sp.tws {c} (h : Sp (bar ρ) σ L n c) (χ) : Sp (bar (tws χ ρ)) (tws χ σ) L n c :=
  h.tensor (.line χ) (ActsByMeans.tws h.1.2 χ) (h.2.tws χ) (LinearMap.lsmul _ _) (LinearMap.lsmul _ _) (TensorProduct.lid (ZMod p) A).bijective .smul .smul
    (by simp [smul_smul, mul_comm]) (by simp [smul_smul, mul_comm]) (fun s l a b => h.isCocycle_of_spherical.add s l a trivial b trivial)
    fun s l r a => (linOn_of_add (h.isCocycle_of_spherical.add s l)).smul r a trivial

theorem Sp.spherical_of_twist {c χ} (h : Sp (bar (OrientedSphereDiagram.tws χ ρ)) (OrientedSphereDiagram.tws χ σ) L n c) : Sp (bar ρ) σ L n c := by
  convert h.tws (invMonoidHom.comp χ) <;> ext γ <;> simp [((Group.isUnit γ).map χ).ne_zero]

theorem sp₀_triv (L : Pic p G) (φ : A →ₗ[ZMod p] B) : Sp₀ (1 : ModPRepresentation p Γ A) 1 (Pic.comap 1 L) φ := by
  have this (L : Pic p Unit) : Sp₀ (1 : ModPRepresentation p Unit A) 1 L φ := (sp₀_iff (fun _ => .id) fun _ => .id).2 <|
    sph_of_noMaps (fun n l => (Cx.split_of_subsingleton (fun _ _ => rfl) _).noMaps_of_bounded fun _ _ _ m => (Dg.mem_complex_degree_iff.1 m).imp_left (by omega))
      ⟨⟨fun _ => φ.map_add, fun _ _ _ m => Dg.mem_complex_degree_iff.2 ((Dg.mem_complex_degree_iff.1 m).imp (by omega) fun e => (congrArg φ e).trans φ.map_zero), fun _ _ => rfl⟩,
        fun _ _ => φ.map_zero.symm⟩
  exact (Sp.res (this (Pic.comap 1 L)) (1 : Γ →* Unit)).cast (Pic.comap_comp ..).symm

theorem Sp.eq_one {χ χ' : Γ →* ZMod p} {φ} (h : Sp₀ (line p χ) (line p χ') L φ) (ne : φ 1 ≠ 0) : L = 1 :=
  (Pic.eq_one_of_sph (χ := χ.toHomUnits) (χ' := χ'.toHomUnits) ((sp₀_iff (.line χ) h.2).1 h) ne).2

theorem eq_one_of_triv {φ} (h : Sp₀ (1 : ModPRepresentation p Γ (ZMod p)) σ L φ) (ne : φ 1 ≠ 0) (one : σ = 1) : L = 1 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (ZMod p) ne
  subst one
  have := Sp.post h (sp₀_triv (1 : Pic p Γ) f)
  rw [map_one, mul_one, show (1 : ModPRepresentation p Γ (ZMod p)) = line p 1 by ext; simp] at this
  exact Sp.eq_one this hf

theorem comap_one (L : Pic p G) : Pic.comap (1 : Γ →* G) L = 1 := eq_one_of_triv (sp₀_triv L .id) one_ne_zero rfl

theorem Coc.exists_factor_gammaSpaceModel_iff {Δ : Subgroup Γ} [Δ.Normal] (h : Coc Φ σ n c) (tr : Tr (Φ.res Δ.subtype) n c) (k : Coc Φ τ m c') (fix : ∀ (x : Δ) b, τ x b = b)
    (nz : IsNotCoboundary (Φ.res Δ.subtype) m c') :
    ∃ φ : B →ₗ[ZMod p] C, (∀ γ b, φ (σ γ b) = τ γ (φ b)) ∧ φ ≠ 0 ∧ ∀ L, Sp Φ τ L m c' ↔ Sp Φ τ L n fun s a => φ (c s a) := by
  obtain ⟨φ, e, dg, cy⟩ := h.factor tr k fix
  obtain ⟨rfl, ne⟩ := dg nz
  have : (Φ.res Δ.subtype).desc (cut m fun s a => φ (c s a)) = φ ∘ₗ (Φ.res Δ.subtype).desc (cut m c) := Sys.hom_ext fun s _ a m => by
    rw [((h.map φ e).isCo Δ.subtype fix).desc_of m, LinearMap.comp_apply, tr.desc_of m]; simp [cut, apply_ite φ]
  exact ⟨φ, e, ne, fun L => ⟨fun s => s.of_cycles tr (h.map φ e) fix (by rwa [this]), fun s => s.of_cycles tr k fix fun x cl => by
    rw [this]; exact (cy x cl).symm⟩⟩

variable {q : Γ →* G} {σ : ModPRepresentation p G B} {τ : ModPRepresentation p G C} {L M : Pic p G} (su : Surjective q)
include su

theorem exists_gammaSpaceModel_trace (v : Φ.HasMeans p) {t : List V → A → ZMod p} (h : (Φ.res q.ker.subtype).IsTrace n t ⊤) :
    ∃ (L : Pic p G) (χ : G →* ZMod p) (c : _), Sp Φ ((line p χ).comp q) (Pic.comap q L) n c ∧ Tr (Φ.res q.ker.subtype) n c := by
  obtain ⟨χ, L, c, s, tr, -⟩ := (ext_ker su).exists_spherical v h 1
  rw [one_mul] at s
  exact ⟨L, (Units.coeHom _).comp χ, c, ⟨v, fun _ => ActsByMeans.line _ _, s⟩, .of_trace tr (v.1.res _ q.ker.subtype_injective)⟩

theorem Sp.cancel (h : Sp Φ (σ.comp q) (Pic.comap q L) n c) (tr : Tr (Φ.res q.ker.subtype) n c) (φ : B →ₗ[ZMod p] C)
    (e : ∀ γ b, φ (σ γ b) = τ γ (φ b)) (k : Sp Φ (τ.comp q) (Pic.comap q M) n fun s a => φ (c s a)) : Sp₀ σ τ (L⁻¹ * M) φ := by
  have a : ActsByMeans σ := su.forall.2 h.2
  have b : ActsByMeans τ := su.forall.2 k.2
  have := ((ext_ker su).sph_of_trace (v := h.1) (X := .ofRep σ a) (Y := .ofRep τ b) tr φ.toAddMonoidHom e
    (h.3.congr fun _ _ l _ _ => (if_pos l).symm) (k.3.congr fun _ _ l _ _ => congrArg φ (if_pos l).symm)).twist' L⁻¹
  rw [smul_smul, smul_smul, inv_mul_cancel, one_smul] at this
  exact (sp₀_iff a b).2 this

theorem Sp.factor (h : Sp Φ (σ.comp q) (Pic.comap q L) n c) (tr : Tr (Φ.res q.ker.subtype) n c) (k : Sp Φ (τ.comp q) (Pic.comap q M) m c')
    (nz : IsNotCoboundary (Φ.res q.ker.subtype) m c') : ∃ φ : B →ₗ[ZMod p] C, φ ≠ 0 ∧ Sp₀ σ τ (L⁻¹ * M) φ := by
  obtain ⟨φ, e, ne, i⟩ := h.isCocycle_of_spherical.exists_factor_gammaSpaceModel_iff tr k.isCocycle_of_spherical (fun x b => by simp [q.mem_ker.1 x.2]) nz
  exact ⟨φ, ne, h.cancel su tr φ (su.forall.2 e) ((i _).1 k)⟩

theorem Sp.unique {χ χ' : G →* ZMod p} {c c'} (h : Sp Φ ((line p χ).comp q) (Pic.comap q L) n c) (tr : Tr (Φ.res q.ker.subtype) n c)
    (k : Sp Φ ((line p χ').comp q) (Pic.comap q M) m c') (nz : IsNotCoboundary (Φ.res q.ker.subtype) m c') : L = M := by
  obtain ⟨φ, ne, s⟩ := h.factor su tr k nz
  exact inv_mul_eq_one.1 (Sp.eq_one s fun z => ne (LinearMap.ext_ring z))

omit su in
theorem Sp.of_pull {r : Γ' →* Γ} (su : Surjective (q.comp r)) {π f} (v : Φ.HasMeans p) (k : Ψ.IsMap Φ r π f) (me : IsMean p f)
    (qi : (Ψ.res (q.comp r).ker.subtype).IsMap (Φ.res q.ker.subtype) (fun x => ⟨r x, x.2⟩) π f →
      IsQuasiIsomorphism ((Ψ.res (q.comp r).ker.subtype).map (Φ.res q.ker.subtype) π f)) (co : Coc Φ (σ.comp q) n c)
    (h : Sp Ψ (σ.comp (q.comp r)) (Pic.comap (q.comp r) L) n fun s a => c (s.map π) (f a)) : Sp Φ (σ.comp q) (Pic.comap q L) n c :=
  have a : ActsByMeans σ := su.forall.2 h.2
  ⟨v, fun _ => a _, (ext_ker (Surjective.of_comp (g := r) su)).spherical_of_pull (X := .ofRep σ a) (ext_ker su)
    (k.famHom h.1 v fun _ _ x _ => by simp [me x]) (qi ⟨fun x => k.1 x, k.2, fun x => k.3 x, k.4, k.5⟩) (co.fam v) h.3⟩

end ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
