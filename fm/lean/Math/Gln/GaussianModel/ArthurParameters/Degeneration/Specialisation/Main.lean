import Gln.GaussianModel.ArthurParameters.Degeneration.Specialisation.Degree
import Gln.GaussianModel.ArthurParameters.Degeneration.ReesDegeneration.Points

noncomputable section
namespace ArthurParameters.Cut.Carrier.Model
open RamanujanBound Variety
variable {k : Type} [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime] {X : Variety k} [X.Projective] [IsDomain X.A] [X.Integral] {Γ : Type} [Group Γ]
  {C : X.Covering Γ} [C.Smooth] {T : Bool → Cone k} {𝒦 : Carrier C T} (R : 𝒦.Model) [R.Full]

def leads (c : 𝒦.Sites) : Special.Leads R.rees c where
  val := R.val
  val_ring := R.val_ring
  val_t := R.val_t
  val_mem f := val_sec (R := R) f.mem
  val_fil f := val_fil (R := R) f.mem c
  val_inj f := R.val_inj' f.mem
  lead := R.lead c
  lead_eq f := lead_eq (R := R) f.mem
  relevant z := (Full.near (R := R) c z).relevant
  onto h := by
    obtain ⟨z, rfl⟩ := exists_divisorPoint_eq (R := R) (c := c) h
    exact ⟨z, fun s => mem_divisorPoint_ideal_iff_lead (R := R) s.mem⟩
  has z g n _ h fil := let ⟨e, b, m, ne, a, m', v⟩ := Full.has (d := (g, fun _ => n)) (Full.near (R := R) c z) h fil
    ⟨⟨e, b, m⟩, ⟨_, a, m'⟩, ne, rfl, v⟩
  inj z f h := let ⟨e, b, m, p⟩ := (Full.near (R := R) c z).inj f.mem h; ⟨⟨e, b, m⟩, p⟩
  surj z g _ h := let ⟨e, b, m, p⟩ := (Full.near (R := R) c z).surj (d := g) h; ⟨⟨e, b, m⟩, p⟩
  ample := 𝒦.exists_unit c.2

theorem nonempty_special (good : R.rees.Good) (c : 𝒦.Sites) : Nonempty (R.rees.Special c) := have := Fact.mk good; ⟨(R.leads c).special⟩

end ArthurParameters.Cut.Carrier.Model
