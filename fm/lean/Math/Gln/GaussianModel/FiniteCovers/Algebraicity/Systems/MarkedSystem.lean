import Gln.GaussianModel.FiniteCovers.Algebraicity.Systems.Completeness
import Gln.GaussianModel.FiniteCovers.Algebraicity.Systems.FibreAction
import Gln.GaussianModel.FiniteCovers.Algebraicity.CoverLaws.Subsystem
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FiniteCoverTheory.Systems
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors Constants On)
open Entropy (Gauss Model Reg Gates)
open Shtuka₂ FiniteCoverTheory.Flags FiniteCoverTheory.DivisibilityMarkings DivisibilityMarkings.Host DivisibilityMarkings.Av DivisibilityMarkings.Inside
open Systems.Frame (generic)

variable {W : Lin} [World W] {C : Constants W} {Γ : Gauss C} {Ω A : Type} [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A]

theorem exists_change (M N : Model Γ Ω) : ∃ f, IsEmb f ∧ ∀ X, (generic W).ev N X = f ((generic W).ev M X) := by
  obtain ⟨γ, rfl⟩ := MulAction.exists_smul_eq Gates M N
  exact ⟨_, isEmb_smul (Γ.gate γ), (generic W).ev_smul M γ⟩

theorem exists_change_flag (M N : Model Γ Ω) : ∃ f, IsEmb f ∧ ∀ y, (generic W).member N y = GaussianFoundations.Flag.map ((generic W).member M y) f :=
  (exists_change M N).imp fun _ h => ⟨h.1, fun y => by
    exact GaussianFoundations.Flag.ext fun _ => h.2 _⟩

theorem generic_chart (M : Model Γ Ω) {ι : Type} [Finite ι] {q : ι → Setoid Ω} (h : IsChart q) (c) :
    ((generic W).member M (((generic W).system Γ).chart q c)) = bits M q (√(Real.log 2) • c) :=
  (generic W).ev_chart M h c

variable [Sheaves W] [Places W] (Γ)

def inside : In W ((generic W).system Γ) where
  sub := (generic W).ev (fresh Γ _ 0)
  embed _ _ _ := ((generic W).isEmb_ev _)
  iso e := (exists_change _ _).imp fun _ h => ⟨h.1, fun X => ((generic W).ev_push ..).trans (h.2 X)⟩
  prod Ω A _ _ _ _ := by
    obtain ⟨P, S, T, s, t, d⟩ := exists_apart Γ Ω A
    obtain ⟨φ, ψ, p, l, r⟩ := exists_isProd (W := W) ((Set.to_countable _).image _) ((Set.to_countable _).image _) d
    obtain ⟨f, i, a⟩ := exists_change (fresh Γ Ω 0) (P.restrict .fst)
    obtain ⟨g, j, b⟩ := exists_change (fresh Γ A 0) (P.restrict .snd)
    obtain ⟨h, k, c⟩ := exists_change P (fresh Γ _ 0)
    refine ⟨_, _, k.isProd ((p.comp_left i).comp_right j), fun X => (c _).trans (congrArg h ?_), fun X => (c _).trans (congrArg h ?_)⟩
    · refine .trans ?_ ((l _ ((generic W).on_ev s X)).symm.trans (congrArg φ (a X))); exact (generic W).ev_push ..
    · refine .trans ?_ ((r _ ((generic W).on_ev t X)).symm.trans (congrArg ψ (b X))); rw [← Frame.ev_push, ← Frame.inr_eq]; rfl
  clear {Ω _} _ _ _ q c h := by
    have := neutral_bits (fresh Γ Ω 0) h (√(Real.log 2) • c)
    rw [← generic_chart _ h] at this
    exact this
  system ω := (Frame.fibre ω).system Γ
  exact ω := (Frame.fibre ω).exact Γ
  hom ω := (Frame.fibre ω).hom Γ
  exists_embed ω Ω _ _ := ⟨_, ((Frame.fibre ω).isEmb_ev (fresh Γ Ω 0)), (Frame.fibre ω).ev_down _⟩

variable {G : Type} [Finite G] {𝒟 : PrimeDivisors W Nat.Primes} (K : Cells 𝒟 G) [Terms W K]

variable {K} in
theorem av_in_on {S : Set GaussianFoundations.Site} (c : S.Countable) {m : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} (h : IsMarking K.Split m) (o : ∀ v, (m v).In (On S ·)) :
    (av m).In (On S ·) := fun t => (GaussianFoundations.on_iff c).2 fun g k => by
  have i := isEmb_perm (W := W) g
  have e (v) : GaussianFoundations.Flag.map (m v) (.ofEmb (GaussianFoundations.perm g)) = m v := GaussianFoundations.Flag.ext fun t => (GaussianFoundations.Flag.map_apply ..).trans (On.fixed (o v t) k)
  refine (GaussianFoundations.Flag.map_apply (av m) (.ofEmb (GaussianFoundations.perm g)) t).symm.trans ?_
  simp only [← average_map_embedding i h, e]

theorem exists_member_eq_av {m : ℕ × G → ((generic W).system Γ).Flag Ω} (h : IsMarking K.Split m) :
    ∃ y, ∀ M : Model Γ Ω, (generic W).member M y = av fun v => (generic W).member M (m v) :=
  have k (M : Model Γ Ω) := emb_marking ((generic W).isEmb_ev M) h
  (generic W).exists_member (fun γ M => by simp only [Frame.member_smul]; exact average_map_embedding (isEmb_smul _) (k M))
    fun M _ c => av_in_on ((Set.to_countable _).image _) (k M) fun _ => (generic W).on_member c _

theorem exists_up_eq_av {m : ℕ × G → ((generic W).system Γ).Flag Ω} (h : IsMarking K.Split m) :
    ∃ y : ((generic W).system Γ).Flag Ω, up (inside Γ) y = av fun v => up (inside Γ) (m v) := by
  obtain ⟨y, e⟩ := exists_member_eq_av Γ K h
  exact ⟨y, e (fresh Γ Ω 0)⟩

def marked : Marked G := (inside Γ).marked (K := K) (exists_up_eq_av Γ K)

def link : Link K (marked Γ K) := (inside Γ).link (exists_up_eq_av Γ K)

variable {Γ K} (M : Model Γ Ω) (y z : (marked Γ K).Flag Ω)

def subAt : GaussianFoundations.Flag.Map ((marked Γ K).L Ω) (W.Sub Unit) := (generic W).ev M

abbrev member : GaussianFoundations.Flag (W.Sub Unit) := GaussianFoundations.Flag.map y (subAt M)

omit [Finite Ω] [Nonempty Ω] in
theorem embed_subAt : GaussianFoundations.Flag.Map.IsEmb (subAt (K := K) M) := ((generic W).isEmb_ev M)

theorem exists_up : ∃ f, IsEmb f ∧ ∀ y, member M y = GaussianFoundations.Flag.map (up (link Γ K).toIn y) f := exists_change_flag (fresh Γ Ω 0) M

theorem height_member : height (member M y) = height y := let ⟨_, i, e⟩ := exists_up (K := K) M; e y ▸ height_map_eq₂ i _

theorem neutral_member : Neutral (member M y) ↔ Neutral y := let ⟨_, i, e⟩ := exists_up (K := K) M; e y ▸ neutral_map_iff_of_isEmb i _

theorem J_member (v : ℕ × G) : J v (member M y) (member M z) = J v y z := by
  obtain ⟨_, i, e⟩ := exists_up (K := K) M
  rw [e, e, J_emb _ _ _ i, Link.J_up]

theorem average_member {m : ℕ × G → (marked Γ K).Flag Ω} (h : IsMarking K.Split m) : av (fun v => member M (m v)) = member M (av m) := by
  obtain ⟨_, i, e⟩ := exists_up (K := K) M
  simp only [e, average_map_embedding i (emb_marking ((link Γ K).embed Ω) h), (link Γ K).average_lift h]

theorem member_move (e : A ≃ Ω) (x : (marked Γ K).Flag A) : member M ((marked Γ K).move e x) = member (M.restrict (.ofEquiv e.symm)) x :=
  (congrArg (member M) ((marked Γ K).toSystem.move_eq e x)).trans (GaussianFoundations.Flag.ext fun t => (generic W).ev_push M (.ofEquiv e.symm) (x t))

theorem member_oplus (P : Model Γ (Ω × A)) (x : (marked Γ K).Flag A) :
    member P ((marked Γ K).oplus y x) = (member (P.restrict .fst) y + member (P.restrict .snd) x) :=
  (congrArg (member P) ((marked Γ K).toSystem.oplus_eq_map y x)).trans <| ((embed_subAt P).map_add ..).trans <|
    congrArg₂ (@HAdd.hAdd (GaussianFoundations.Flag _) _ _ instHAdd) (GaussianFoundations.Flag.ext fun t => (generic W).ev_push P .fst (y t))
      (GaussianFoundations.Flag.ext fun t => (congrArg (subAt (K := K) P) (congrFun ((generic W).inr_eq Γ) (x t))).trans ((generic W).ev_push P .snd (x t)))

theorem member_chart {ι : Type} [Finite ι] {q : ι → Setoid Ω} (h : IsChart q) (c) :
    (member M ((marked Γ K).chart q c)) = bits M q (√(Real.log 2) • c) := generic_chart M h c

theorem member_read {q : Setoid Ω} (h : IsEquipartitionReading q) : (member M ((marked Γ K).read q)) = √(Real.log 2) • M.flag (Quotient.mk q) :=
  (generic W).ev_read M h

end FiniteCoverTheory.Systems
