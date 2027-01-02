"""Controllers and CLI Presentation Layer."""

__all__ = ["ReportPresenter"]


def __getattr__(name: str):
    if name == "ReportPresenter":
        from .report_presenter import ReportPresenter

        return ReportPresenter
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
